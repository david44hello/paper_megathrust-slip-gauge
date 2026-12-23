-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.Affine
public import MegathrustSlipGauge.Proofs.WeakHarmonic

/-!
# Displacements without strain are rigid motions, and they have no jump

If the weak strain of `u` is zero, then the integrals `J i k l = ∫ u_i ∂_k ∂_l χ` are symmetric in the
last two indices and antisymmetric in the first two, so they vanish. Therefore `u` is affine on small
balls, and by unique continuation for weakly harmonic functions it is the same affine map on the whole
connected set. A rigid motion satisfies Green's formula without a jump.
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set
open scoped ContDiff

/-! ### Integrability and simple test tensor fields -/

/-- A locally integrable function times a test function is integrable. -/
theorem IsTestFunction.integrableOn_mul {U : Set Space} {f χ : Space → ℝ}
    (hf : LocallyIntegrableOn f U) (hχ : IsTestFunction U χ) :
    IntegrableOn (fun x => f x * χ x) U := by
  have h1 : IntegrableOn f (tsupport χ) :=
    (hf.mono_set hχ.support).integrableOn_isCompact hχ.compact
  have h2 : IntegrableOn (fun x => f x * χ x) (tsupport χ) :=
    h1.mul_continuousOn hχ.smooth.continuous.continuousOn hχ.compact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2 |>.integrableOn
  exact subset_tsupport χ (right_ne_zero_of_mul hx)

/-- The symmetric tensor `(e_p ⊗ e_q + e_q ⊗ e_p) / 2`. -/
noncomputable def symUnit (p q : Fin 3) : Tensor := fun a b =>
  ((if a = p then 1 else 0) * (if b = q then 1 else 0) +
    (if a = q then 1 else 0) * (if b = p then 1 else 0)) / 2

theorem isTestTensor_symUnit {U : Set Space} {χ : Space → ℝ} (h : IsTestFunction U χ) (p q : Fin 3) :
    IsTestTensor U fun x a b => χ x * symUnit p q a b := by
  refine isTestTensor_of_components (fun a b => ⟨h.smooth.mul contDiff_const, h.compact.mul_right,
    (closure_mono fun x hx => left_ne_zero_of_mul hx).trans h.support⟩) fun x a b => ?_
  simp only [symUnit]
  ring

theorem pd_mul_const {χ : Space → ℝ} (h : ContDiff ℝ ∞ χ) (c : ℝ) (j : Fin 3) (x : Space) :
    pd j (fun y => χ y * c) x = pd j χ x * c := by
  have hd : DifferentiableAt ℝ χ x := (h.differentiable (by simp)).differentiableAt
  simp only [pd, fderiv_mul_const hd c, smul_apply, smul_eq_mul]
  ring

theorem dotDiv_symUnit {χ : Space → ℝ} (h : ContDiff ℝ ∞ χ) (p q : Fin 3) (u x : Space) :
    dotDiv u (fun y a b => χ y * symUnit p q a b) x = (u p * pd q χ x + u q * pd p χ x) / 2 := by
  rw [dotDiv_eq (contDiff_pi.2 fun a => contDiff_pi.2 fun b => h.mul contDiff_const)]
  simp only [pd_mul_const h, symUnit]
  fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three] <;> ring

theorem ddot_symUnit (e : Tensor) (c : ℝ) (p q : Fin 3) :
    ddot e (fun a b => c * symUnit p q a b) = c * ((e p q + e q p) / 2) := by
  simp only [ddot, symUnit]
  fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three] <;> ring

/-! ### Zero strain means a rigid motion -/

section Rigid

variable {U : Set Space} {u : Space → Space}

theorem locallyIntegrableOn_component (hu : LocallyIntegrableOn u U) (i : Fin 3) :
    LocallyIntegrableOn (fun x => u x i) U := fun x hx => by
  obtain ⟨s, hs, h⟩ := hu x hx
  exact ⟨s, hs, (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp h⟩

/-- The weak form of `ε(u) = 0` for the components: `∫ u_p ∂_q χ = - ∫ u_q ∂_p χ`. -/
theorem integral_antisymm (hu : LocallyIntegrableOn u U)
    (h : ∀ Φ : Space → Tensor, IsTestTensor U Φ → ∫ x in U, dotDiv (u x) Φ x = 0) (p q : Fin 3)
    {χ : Space → ℝ} (hχ : IsTestFunction U χ) :
    ∫ x in U, u x p * pd q χ x = -∫ x in U, u x q * pd p χ x := by
  have h1 := h _ (isTestTensor_symUnit hχ p q)
  simp only [dotDiv_symUnit hχ.smooth] at h1
  rw [integral_div, integral_add ((hχ.pd q).integrableOn_mul (locallyIntegrableOn_component hu p))
    ((hχ.pd p).integrableOn_mul (locallyIntegrableOn_component hu q))] at h1
  linarith

/-- If the weak strain is zero, all weak second derivatives are zero. -/
theorem integral_second_eq_zero (hu : LocallyIntegrableOn u U)
    (h : ∀ Φ : Space → Tensor, IsTestTensor U Φ → ∫ x in U, dotDiv (u x) Φ x = 0) (i k l : Fin 3)
    {χ : Space → ℝ} (hχ : IsTestFunction U χ) : ∫ x in U, u x i * pd k (pd l χ) x = 0 := by
  have hc : ∀ a b c : Fin 3, ∫ x in U, u x a * pd b (pd c χ) x = ∫ x in U, u x a * pd c (pd b χ) x :=
    fun a b c => by rw [pd_comm hχ.smooth b c]
  have ha : ∀ a b c : Fin 3, ∫ x in U, u x a * pd b (pd c χ) x = -∫ x in U, u x b * pd a (pd c χ) x :=
    fun a b c => integral_antisymm hu h a b (hχ.pd c)
  linarith [ha i k l, hc k i l, ha k l i, hc l k i, ha l i k, hc i l k]

/-- The partial derivatives of an affine function. -/
theorem pd_affine (a : ℝ) (w : Fin 3 → ℝ) (j : Fin 3) (x : Space) :
    pd j (fun y : Space => a + ∑ k, w k * y k) x = w j := by
  have h1 : HasFDerivAt (fun y : Space => a + ∑ k, w k * y k)
      (∑ k, w k • (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.const_add a (HasFDerivAt.fun_sum fun k _ => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ).hasFDerivAt.const_mul (w k)
  rw [pd, h1.fderiv]
  simp

theorem contDiff_affine (a : ℝ) (w : Fin 3 → ℝ) :
    ContDiff ℝ ∞ fun y : Space => a + ∑ k, w k * y k := by
  fun_prop

/-- Integration by parts for an affine function. -/
theorem integral_affine_mul_pd (a : ℝ) (w : Fin 3 → ℝ) {χ : Space → ℝ} (hχ : IsTestFunction U χ)
    (j : Fin 3) : ∫ x in U, (a + ∑ k, w k * x k) * pd j χ x = -(w j * ∫ x, χ x) := by
  rw [setIntegral_mul_test (hχ.pd j), integral_mul_pd (contDiff_affine a w) hχ j]
  simp only [pd_affine, integral_const_mul]

/-- An affine function is weakly harmonic. -/
theorem integral_affine_mul_lap (a : ℝ) (w : Fin 3 → ℝ) {χ : Space → ℝ} (hχ : IsTestFunction U χ) :
    ∫ x in U, (a + ∑ k, w k * x k) * lap χ x = 0 := by
  have hl : LocallyIntegrableOn (fun x : Space => a + ∑ k, w k * x k) U :=
    (contDiff_affine a w).continuous.locallyIntegrable.locallyIntegrableOn U
  simp only [lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => ((hχ.pd j).pd j).integrableOn_mul hl]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_affine_mul_pd a w (hχ.pd j) j]
  have h1 := integral_mul_pd (φ := fun _ => (1 : ℝ)) contDiff_const hχ j
  have h2 : ∀ x : Space, pd j (fun _ : Space => (1 : ℝ)) x = 0 := fun x => by simp [pd]
  simp only [one_mul, h2, zero_mul, integral_zero, neg_zero] at h1
  rw [h1, mul_zero, neg_zero]

/-- There is a test function with integral one in every nonempty open set. -/
theorem exists_test_integral_one (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ χ : Space → ℝ, IsTestFunction U χ ∧ ∫ x, χ x = 1 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨β.normed volume, ⟨β.contDiff_normed, β.hasCompactSupport_normed, ?_⟩, β.integral_normed⟩
  rw [β.tsupport_normed_eq]
  exact (Metric.closedBall_subset_ball (by simp only [β]; linarith)).trans hrU

/-- **Zero strain means a rigid motion.** Let `u` be locally integrable on the connected open set `U`
with weak strain zero. Then `u x = a + W x` almost everywhere with a skew-symmetric matrix `W`. -/
theorem exists_rigid_motion (hU : IsOpen U) (hc : IsConnected U) (hu : LocallyIntegrableOn u U)
    (h : ∀ Φ : Space → Tensor, IsTestTensor U Φ → ∫ x in U, dotDiv (u x) Φ x = 0) :
    ∃ (a : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ), (∀ i j, W i j = -W j i) ∧
      ∀ᵐ x ∂volume.restrict U, ∀ i, u x i = a i + ∑ j, W i j * x j := by
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
  have hloc := locallyIntegrableOn_component hu
  -- affine on one ball
  have hball : ∀ i, ∃ (a : ℝ) (w : Fin 3 → ℝ),
      ∀ᵐ x ∂volume.restrict (Metric.ball p r), u x i = a + ∑ j, w j * x j := fun i => by
    refine exists_affine_of_weak_second_derivatives hr ((hloc i).mono_set hrU) fun k l χ hχ => ?_
    have h1 := integral_second_eq_zero hu h i k l (hχ.mono hrU)
    rw [setIntegral_mul_test (((hχ.mono hrU).pd l).pd k)] at h1
    rwa [setIntegral_mul_test ((hχ.pd l).pd k)]
  choose a W haW using hball
  -- the same affine map everywhere
  have hall : ∀ i, ∀ᵐ x ∂volume.restrict U, u x i - (a i + ∑ j, W i j * x j) = 0 := fun i => by
    have hl : LocallyIntegrableOn (fun x : Space => a i + ∑ j, W i j * x j) U :=
      (contDiff_affine (a i) (W i)).continuous.locallyIntegrable.locallyIntegrableOn U
    have hharm : IsWeaklyHarmonic U fun x => u x i - (a i + ∑ j, W i j * x j) := by
      refine ⟨(hloc i).sub hl, fun χ hχ => ?_⟩
      have hlap : ∀ f : Space → ℝ, LocallyIntegrableOn f U →
          IntegrableOn (fun x => f x * lap χ x) U := fun f hf => by
        simp only [lap, Finset.mul_sum]
        exact integrable_finsetSum _ fun j _ => ((hχ.pd j).pd j).integrableOn_mul hf
      simp only [sub_mul]
      rw [integral_sub (hlap _ (hloc i)) (hlap _ hl), integral_affine_mul_lap (a i) (W i) hχ, sub_zero]
      simp only [lap, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => ((hχ.pd j).pd j).integrableOn_mul (hloc i)]
      exact Finset.sum_eq_zero fun j _ => integral_second_eq_zero hu h i j j hχ
    refine hharm.ae_eq_zero hU hc.isPreconnected Metric.isOpen_ball ⟨p, Metric.mem_ball_self hr⟩ hrU ?_
    filter_upwards [haW i] with x hx
    rw [hx, sub_self]
  refine ⟨a, W, fun i j => ?_, ?_⟩
  · obtain ⟨χ, hχ, h1⟩ := exists_test_integral_one hU hc.nonempty
    have key : ∀ k l : Fin 3, ∫ x in U, u x k * pd l χ x = -W k l := fun k l => by
      have h2 : ∫ x in U, u x k * pd l χ x = ∫ x in U, (a k + ∑ j, W k j * x j) * pd l χ x := by
        refine integral_congr_ae ?_
        filter_upwards [hall k] with x hx
        rw [sub_eq_zero.1 hx]
      rw [h2, integral_affine_mul_pd (a k) (W k) hχ l, h1, mul_one]
    have h3 := integral_antisymm hu h i j hχ
    rw [key, key] at h3
    linarith
  · filter_upwards [ae_all_iff.2 hall] with x hx i
    exact sub_eq_zero.1 (hx i)

end Rigid

/-! ### A rigid motion has no jump -/

/-- A rigid motion satisfies `∫ u · div Φ = 0` for every test tensor field in the space. -/
theorem integral_dotDiv_rigid (a : Fin 3 → ℝ) {W : Fin 3 → Fin 3 → ℝ} (hW : ∀ i j, W i j = -W j i)
    {u : Space → Space} (hu : ∀ᵐ x, ∀ i, u x i = a i + ∑ j, W i j * x j) {Φ : Space → Tensor}
    (hΦ : IsTestTensor univ Φ) : ∫ x, dotDiv (u x) Φ x = 0 := by
  have hl : ∀ i, LocallyIntegrableOn (fun x : Space => a i + ∑ k, W i k * x k) univ := fun i =>
    (contDiff_affine (a i) (W i)).continuous.locallyIntegrable.locallyIntegrableOn univ
  have h1 : ∫ x, dotDiv (u x) Φ x =
      ∫ x in univ, ∑ i, ∑ j, (a i + ∑ k, W i k * x k) * pd j (fun y => Φ y i j) x := by
    rw [setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [dotDiv_eq hΦ.smooth]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hx i]
  have hint : ∀ i j, IntegrableOn
      (fun x : Space => (a i + ∑ k, W i k * x k) * pd j (fun y => Φ y i j) x) univ := fun i j =>
    ((hΦ.component i j).pd j).integrableOn_mul (hl i)
  rw [h1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [integral_finsetSum _ fun j _ => hint _ j,
    fun i j => integral_affine_mul_pd (a i) (W i) (hΦ.component i j) j]
  have hs : ∀ i j, ∫ x, Φ x i j = ∫ x, Φ x j i := fun i j => by simp only [hΦ.symm _ i j]
  simp only [Fin.sum_univ_three]
  linear_combination (-(∫ x, Φ x 0 0) / 2) * (hW 0 0) + (-(∫ x, Φ x 1 1) / 2) * (hW 1 1) +
    (-(∫ x, Φ x 2 2) / 2) * (hW 2 2) - (∫ x, Φ x 0 1) * (hW 0 1) - (∫ x, Φ x 0 2) * (hW 0 2) -
    (∫ x, Φ x 1 2) * (hW 1 2) + W 1 0 * hs 0 1 + W 2 0 * hs 0 2 + W 2 1 * hs 1 2

/-- A jump `g` with `∫_Γ (g ⊗ n) : Φ = 0` for all test tensor fields is zero almost everywhere. -/
theorem jump_ae_eq_zero {Ω : Set Space} (hΩ : IsOpen Ω) (F : Fault) (hF : F.surface ⊆ Ω)
    {g : Space → Space} (hg : Integrable g F.area)
    (h : ∀ Φ : Space → Tensor, IsTestTensor Ω Φ →
      ∫ x, ddot (fun i j => g x i * F.normal x j) (Φ x) ∂F.area = 0) :
    ∀ᵐ x ∂F.area, g x = 0 := by
  have hmem : ∀ᵐ x ∂F.area, x ∈ F.surface := ae_restrict_mem F.measurable_surface
  have hgi : ∀ i, Integrable (fun x => g x i) F.area := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).integrable_comp hg
  have hn : ∀ i, Measurable fun x => F.normal x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).measurable.comp F.measurable_normal
  have hprod : ∀ i j, Integrable (fun x => g x i * F.normal x j) F.area := fun i j => by
    refine (hgi i).mul_bdd (c := 1) (hn j).aestronglyMeasurable ?_
    filter_upwards [hmem] with x hx
    exact (EuclideanSpace.norm_eq (F.normal x) ▸ PiLp.norm_apply_le (F.normal x) j).trans
      (by rw [← EuclideanSpace.norm_eq, F.norm_normal x hx])
  have key : ∀ i j, ∀ᵐ x ∂F.area, (g x i * F.normal x j + g x j * F.normal x i) / 2 = 0 := fun i j => by
    have h1 : Integrable (fun x => (g x i * F.normal x j + g x j * F.normal x i) / 2) F.area :=
      ((hprod i j).add (hprod j i)).div_const 2
    have h2 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h1.locallyIntegrable.locallyIntegrableOn Ω) fun χ hs hc ht => by
        have h3 := h _ (isTestTensor_symUnit ⟨hs, hc, ht⟩ i j)
        simpa only [ddot_symUnit, smul_eq_mul] using h3
    filter_upwards [h2, hmem] with x hx hxF
    exact hx (hF hxF)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i), hmem] with x hx hxF
  have hnorm : F.normal x 0 ^ 2 + F.normal x 1 ^ 2 + F.normal x 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.real_norm_sq_eq (F.normal x)
    rw [F.norm_normal x hxF, Fin.sum_univ_three] at h1
    linarith
  have h00 := hx 0 0
  have h11 := hx 1 1
  have h22 := hx 2 2
  have h01 := hx 0 1
  have h02 := hx 0 2
  have h12 := hx 1 2
  generalize F.normal x 0 = n0 at *
  generalize F.normal x 1 = n1 at *
  generalize F.normal x 2 = n2 at *
  ext i
  have hgn : g x 0 * n0 + g x 1 * n1 + g x 2 * n2 = 0 := by linarith
  fin_cases i <;> simp only [PiLp.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination 2 * n0 * h00 + 2 * n1 * h01 + 2 * n2 * h02 - n0 * hgn - g x 0 * hnorm
  · linear_combination 2 * n0 * h01 + 2 * n1 * h11 + 2 * n2 * h12 - n1 * hgn - g x 1 * hnorm
  · linear_combination 2 * n0 * h02 + 2 * n1 * h12 + 2 * n2 * h22 - n2 * hgn - g x 2 * hnorm

/-- **A displacement without strain has no jump.** -/
theorem IsDisplacement.jump_eq_zero {Ω : Set Space} (hΩ : IsOpen Ω) {F : Fault}
    (hF : F.surface ⊆ Ω) (hcut : IsConnected (F.cut Ω)) {u : Space → Space} {E : Space → Tensor}
    {g : Space → Space} (hu : IsDisplacement Ω F u E g)
    (hE : ∀ᵐ x ∂volume.restrict (F.cut Ω), E x = 0) : ∀ᵐ x ∂F.area, g x = 0 := by
  have hopen : IsOpen (F.cut Ω) := hΩ.sdiff isClosed_closure
  have hcutΩ : F.cut Ω ⊆ Ω := sdiff_subset
  have hgreen : ∀ Φ : Space → Tensor, IsTestTensor Ω Φ → ∫ x in F.cut Ω, dotDiv (u x) Φ x =
      -∫ x, ddot (fun i j => g x i * F.normal x j) (Φ x) ∂F.area := fun Φ hΦ => by
    have h1 : ∫ x in F.cut Ω, ddot (E x) (Φ x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hE] with x hx
      simp [hx, ddot]
    rw [← hu.green Φ hΦ, h1, zero_add]
  obtain ⟨a, W, hW, haW⟩ := exists_rigid_motion hopen hcut (hu.locallyIntegrable.mono_set hcutΩ)
    fun Φ hΦ => by
      rw [hgreen Φ ⟨hΦ.smooth, hΦ.compact, hΦ.support.trans hcutΩ, hΦ.symm⟩, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem F.measurable_surface] with x hx
      have h1 : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => (hΦ.support h).2 (subset_closure hx)
      simp [h1, ddot]
  refine jump_ae_eq_zero hΩ F hF hu.integrable_jump fun Φ hΦ => ?_
  rw [← neg_eq_zero, ← hgreen Φ hΦ]
  let v : Space → Space := fun x => WithLp.toLp 2 fun i => a i + ∑ j, W i j * x j
  have hv : ∀ x i, v x i = a i + ∑ j, W i j * x j := fun x i => rfl
  have h1 : ∫ x in F.cut Ω, dotDiv (u x) Φ x = ∫ x in F.cut Ω, dotDiv (v x) Φ x := by
    refine integral_congr_ae ?_
    filter_upwards [haW] with x hx
    have : u x = v x := by ext i; rw [hx i, hv]
    rw [this]
  have h2 : ∫ x in F.cut Ω, dotDiv (v x) Φ x = ∫ x, dotDiv (v x) Φ x := by
    have h3 : F.cut Ω =ᵐ[volume] Ω := sdiff_null_ae_eq_self F.null_closure
    rw [setIntegral_congr_set h3]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h4 : fderiv ℝ Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (hΦ.support (tsupport_fderiv_subset ℝ h))
    simp [dotDiv, h4]
  rw [h1, h2]
  exact integral_dotDiv_rigid a hW (Filter.Eventually.of_forall fun x i => hv x i)
    ⟨hΦ.smooth, hΦ.compact, subset_univ _, hΦ.symm⟩

end MegathrustSlipGauge
