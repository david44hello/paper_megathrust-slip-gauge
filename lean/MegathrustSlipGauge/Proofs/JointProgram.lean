-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import MegathrustSlipGauge.Proofs.Viscosity

/-!
# Theorem 5 (2): the joint program is convex and its minima exist
-/

@[expose] public section

namespace MegathrustSlipGauge

open Matrix Finset MeasureTheory

namespace JointProgram

section Convexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that is convex on the whole space and continuous. -/
def ConvexCont (g : E → ℝ) : Prop := ConvexOn ℝ Set.univ g ∧ Continuous g

/-- A condition whose set of solutions is closed and convex. -/
def ClosedConvex (p : E → Prop) : Prop := IsClosed {x | p x} ∧ Convex ℝ {x | p x}

/-- On a finite-dimensional space every linear functional is convex and continuous. -/
theorem ConvexCont.linear [FiniteDimensional ℝ E] {g : E → ℝ} (hg : IsLinearMap ℝ g) :
    ConvexCont g :=
  ⟨(hg.mk' g).convexOn convex_univ, (hg.mk' g).continuous_of_finiteDimensional⟩

/-- The Euclidean norm of an affine function is convex and continuous. -/
theorem ConvexCont.norm_affine [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : E →ₗ[ℝ] F) (b : F) : ConvexCont fun x => ‖A x - b‖ := by
  refine ⟨?_, (A.continuous_of_finiteDimensional.sub continuous_const).norm⟩
  exact (convexOn_univ_norm (E := F)).comp_affineMap (A.toAffineMap - AffineMap.const ℝ E b)

theorem ConvexCont.add {g h : E → ℝ} (hg : ConvexCont g) (hh : ConvexCont h) :
    ConvexCont fun x => g x + h x := ⟨hg.1.add hh.1, hg.2.add hh.2⟩

theorem ConvexCont.const_mul {g : E → ℝ} (hg : ConvexCont g) {c : ℝ} (hc : 0 ≤ c) :
    ConvexCont fun x => c * g x := ⟨hg.1.smul hc, continuous_const.mul hg.2⟩

/-- Finite sums of convex continuous functions are convex and continuous. -/
theorem ConvexCont.sum {T : Type*} (s : Finset T) {g : T → E → ℝ} (hg : ∀ i ∈ s, ConvexCont (g i)) :
    ConvexCont fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨convexOn_const 0 convex_univ, continuous_const⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- A sublevel set of a convex continuous function is closed and convex. -/
theorem ConvexCont.le_const {g : E → ℝ} (hg : ConvexCont g) (c : ℝ) :
    ClosedConvex fun x => g x ≤ c :=
  ⟨isClosed_le hg.2 continuous_const, by simpa using hg.1.convex_le c⟩

theorem ClosedConvex.and {p q : E → Prop} (hp : ClosedConvex p) (hq : ClosedConvex q) :
    ClosedConvex fun x => p x ∧ q x := ⟨hp.1.inter hq.1, hp.2.inter hq.2⟩

theorem ClosedConvex.all {T : Type*} {p : T → E → Prop} (hp : ∀ i, ClosedConvex (p i)) :
    ClosedConvex fun x => ∀ i, p i x := by
  unfold ClosedConvex
  rw [Set.ofPred_forall]
  exact ⟨isClosed_iInter fun i => (hp i).1, convex_iInter fun i => (hp i).2⟩

theorem ClosedConvex.imp {r : Prop} {p : E → Prop} (hp : r → ClosedConvex p) :
    ClosedConvex fun x => r → p x := by
  by_cases hr : r
  · simpa [hr] using hp hr
  · simp [ClosedConvex, hr, convex_univ]

end Convexity

section Model

variable {κ μ π ι υ : Type*}

/-- The strain of the voxel `v` without its first coordinate, as a Euclidean vector. -/
def offAxis (v : υ) : JointParams μ π ι υ →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun θ := WithLp.toLp 2 fun k => if k = 0 then 0 else θ.2.2 v k
  map_add' x y := by ext k; by_cases hk : k = 0 <;> simp [hk]
  map_smul' c x := by ext k; by_cases hk : k = 0 <;> simp [hk]

/-- The strain of the voxel `v` as a Euclidean vector. -/
def strain (v : υ) : JointParams μ π ι υ →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun θ := WithLp.toLp 2 (θ.2.2 v)
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp

/-- The whitened and projected prediction as a linear map into the Euclidean space. -/
noncomputable def whitened [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι]
    (J : JointModel κ μ π ι υ) (P L : Matrix κ κ ℝ) :
    JointParams μ π ι υ →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun θ := WithLp.toLp 2 (P *ᵥ (L⁻¹ *ᵥ J.predict θ))
  map_add' x y := by
    have h : J.predict (x + y) = J.predict x + J.predict y := by
      simp only [JointModel.predict, Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add,
        Finset.sum_add_distrib, map_add]
      abel
    rw [h, mulVec_add, mulVec_add, WithLp.toLp_add]
  map_smul' c x := by
    have h : J.predict (c • x) = c • J.predict x := by
      simp only [JointModel.predict, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul,
        ← Finset.smul_sum, map_smul, smul_add, smul_sub]
    rw [h, mulVec_smul, mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]

theorem offAxis_norm (θ : JointParams μ π ι υ) (v : υ) :
    ‖offAxis v θ‖ = Real.sqrt (∑ k : Fin 5, if k = 0 then 0 else θ.2.2 v k ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0 <;> simp [offAxis, hk]

theorem strain_norm (θ : JointParams μ π ι υ) (v : υ) : ‖strain v θ‖ = frob θ.2.2 v := by
  rw [EuclideanSpace.norm_eq, frob]
  simp [strain]

/-- The misfit is the Euclidean norm of an affine function of the parameters. -/
theorem misfit_eq [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι]
    (J : JointModel κ μ π ι υ) (P L : Matrix κ κ ℝ) (uobs : κ → ℝ)
    (θ : JointParams μ π ι υ) : eNorm (P *ᵥ (L⁻¹ *ᵥ (uobs - J.predict θ))) =
      ‖whitened J P L θ - WithLp.toLp 2 (P *ᵥ (L⁻¹ *ᵥ uobs))‖ := by
  rw [eNorm_eq, norm_sub_rev, mulVec_sub, mulVec_sub, WithLp.toLp_sub]
  rfl

theorem frob_convexCont [Fintype μ] [Fintype π] [Fintype ι] [Fintype υ] (v : υ) :
    ConvexCont fun θ : JointParams μ π ι υ => frob θ.2.2 v := by
  simpa [strain_norm] using ConvexCont.norm_affine (strain (μ := μ) (π := π) (ι := ι) v) 0

theorem coord_convexCont [Fintype μ] [Fintype π] [Fintype ι] [Fintype υ]
    (v : υ) (k : Fin 5) (c : ℝ) :
    ConvexCont fun θ : JointParams μ π ι υ => c * θ.2.2 v k :=
  .linear ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩

/-- The caps and the misalignment cone are closed convex conditions. -/
theorem admissible_closedConvex [Fintype μ] [Fintype π] [Fintype ι] [Fintype υ]
    (J : JointModel κ μ π ι υ) : ClosedConvex J.Admissible := by
  have cone (v : υ) : ClosedConvex fun θ : JointParams μ π ι υ =>
      0 ≤ θ.2.2 v 0 ∧
        Real.sqrt (∑ k : Fin 5, if k = 0 then 0 else θ.2.2 v k ^ 2) ≤ J.kap * θ.2.2 v 0 := by
    have h1 := (coord_convexCont (μ := μ) (π := π) (ι := ι) v 0 (-1)).le_const 0
    have h2 := ((ConvexCont.norm_affine (offAxis (μ := μ) (π := π) (ι := ι) v) 0).add
      (coord_convexCont v 0 (-J.kap))).le_const 0
    simpa [offAxis_norm] using h1.and h2
  have zero (v : υ) : ClosedConvex fun θ : JointParams μ π ι υ => θ.2.2 v = 0 := by
    have h := (ConvexCont.norm_affine (strain (μ := μ) (π := π) (ι := ι) v) 0).le_const 0
    have he (θ : JointParams μ π ι υ) : ‖strain v θ - 0‖ ≤ 0 ↔ θ.2.2 v = 0 := by
      rw [sub_zero, norm_le_zero_iff]
      exact WithLp.toLp_eq_zero 2
    simpa only [he] using h
  have x0 : ClosedConvex fun θ : JointParams μ π ι υ => ∀ m q, 0 ≤ θ.1 m q := by
    refine .all fun m => .all fun q => ?_
    simpa using (ConvexCont.linear (E := JointParams μ π ι υ) (g := fun θ => -θ.1 m q)
      ⟨fun x y => by simp; ring, fun a x => by simp⟩).le_const 0
  have x1 : ClosedConvex fun θ : JointParams μ π ι υ =>
      ∀ p, ∑ m, (θ.1 m (p, true) + θ.1 m (p, false)) ≤ J.smax := by
    refine .all fun p => (ConvexCont.sum _ fun m _ => .linear
      ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩).le_const _
  have r0 : ClosedConvex fun θ : JointParams μ π ι υ => ∀ m i, 0 ≤ θ.2.1 m i := by
    refine .all fun m => .all fun i => ?_
    simpa using (ConvexCont.linear (E := JointParams μ π ι υ) (g := fun θ => -θ.2.1 m i)
      ⟨fun x y => by simp; ring, fun a x => by simp⟩).le_const 0
  have r1 : ClosedConvex fun θ : JointParams μ π ι υ => ∀ i, ∑ m, θ.2.1 m i ≤ J.rmax := by
    refine .all fun i => (ConvexCont.sum _ fun m _ => .linear
      ⟨fun x y => by simp, fun a x => by simp⟩).le_const _
  exact x0.and (x1.and (r0.and (r1.and (.all fun v =>
    (ClosedConvex.imp fun _ => cone v).and (.imp fun _ => zero v)))))

/-- The feasible set is closed and convex. -/
theorem feasible_closedConvex [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι]
    [Fintype υ] (J : JointModel κ μ π ι υ) (P L : Matrix κ κ ℝ) (tol : ℝ) (uobs : κ → ℝ) :
    ClosedConvex fun θ => θ ∈ J.feasible P L tol uobs := by
  have h := (ConvexCont.norm_affine (whitened J P L)
    (WithLp.toLp 2 (P *ᵥ (L⁻¹ *ᵥ uobs)))).le_const tol
  simp only [← misfit_eq] at h
  exact (admissible_closedConvex J).and h

theorem potency_convexCont [Fintype μ] [Fintype π] [Fintype ι] [Fintype υ]
    (J : JointModel κ μ π ι υ) [DecidablePred J.act] {Vv : υ → ℝ}
    (hVv : ∀ v, 0 < Vv v) : ConvexCont (J.potency Vv) :=
  .sum _ fun v _ => (frob_convexCont v).const_mul (hVv v).le

theorem coaxial_convexCont [Fintype μ] [Fintype π] [Fintype ι] [Fintype υ]
    (J : JointModel κ μ π ι υ) [DecidablePred J.act] (Vv : υ → ℝ) :
    ConvexCont (J.coaxialPotency Vv) :=
  .sum _ fun v _ => coord_convexCont v 0 (Vv v)

/-- One coordinate is at most the Frobenius norm. -/
theorem abs_le_frob (a : υ → Fin 5 → ℝ) (v : υ) (k : Fin 5) : |a v k| ≤ frob a v := by
  rw [frob, Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
  exact Finset.single_le_sum (f := fun k => a v k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)

/-- In the misalignment cone every coordinate is at most `(1 + kap)` times the first one. -/
theorem abs_le_axis {act : υ → Prop} {kap : ℝ} (hkap : 0 ≤ kap) {a : υ → Fin 5 → ℝ}
    (ha : InViscoCone act kap a) {v : υ} (hv : act v) (k : Fin 5) :
    |a v k| ≤ (1 + kap) * a v 0 := by
  obtain ⟨h0, h1⟩ := (ha v).1 hv
  have hk0 := mul_nonneg hkap h0
  by_cases hk : k = 0
  · rw [hk, abs_of_nonneg h0]
    linarith
  · have h2 : |a v k| ≤ Real.sqrt (∑ j : Fin 5, if j = 0 then 0 else a v j ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      have h3 := Finset.single_le_sum (f := fun j : Fin 5 => if j = 0 then 0 else a v j ^ 2)
        (fun j _ => by by_cases hj : j = 0 <;> simp [hj, sq_nonneg]) (mem_univ k)
      simpa [hk] using h3
    linarith

/-- The first strain coordinate is nonnegative in the cone, so the coaxial potency is. -/
theorem coaxial_nonneg [Fintype μ] [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act]
    {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v) {θ : JointParams μ π ι υ} (hθ : J.Admissible θ) :
    0 ≤ J.coaxialPotency Vv θ :=
  Finset.sum_nonneg fun v hv => mul_nonneg (hVv v).le
    ((hθ.2.2.2.2 v).1 (mem_filter.mp hv).2).1

/-- The coaxial potency is at most the viscous potency. -/
theorem coaxial_le_potency [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act] {Vv : υ → ℝ}
    (hVv : ∀ v, 0 < Vv v) (θ : JointParams μ π ι υ) :
    J.coaxialPotency Vv θ ≤ J.potency Vv θ :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_le_frob _ v 0)) (hVv v).le

/-- Admissible parameters with a bounded coaxial potency are bounded: the caps bound the afterslip
and the relocking, and the potency bounds the first strain coordinate of every active voxel. -/
theorem bounded_of_coaxial_le [Fintype μ] [Fintype π] [Fintype ι] [Fintype υ]
    (J : JointModel κ μ π ι υ) [DecidablePred J.act] (hkap : 0 ≤ J.kap)
    {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v) {c : ℝ} (hc : 0 ≤ c) :
    Bornology.IsBounded {θ | J.Admissible θ ∧ J.coaxialPotency Vv θ ≤ c} := by
  have hsum : 0 ≤ ∑ v, c / Vv v := Finset.sum_nonneg fun v _ => div_nonneg hc (hVv v).le
  have hK : 0 ≤ (1 + J.kap) * ∑ v, c / Vv v := mul_nonneg (by linarith) hsum
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|J.smax| + |J.rmax| + (1 + J.kap) * ∑ v, c / Vv v, fun θ hθ => ?_⟩
  obtain ⟨hadm, hle⟩ := hθ
  obtain ⟨hx0, hx1, hr0, hr1, hcone⟩ := id hadm
  have hs := abs_nonneg J.smax
  have hr := abs_nonneg J.rmax
  have hC : 0 ≤ |J.smax| + |J.rmax| + (1 + J.kap) * ∑ v, c / Vv v := by linarith
  rw [norm_prod_le_iff, norm_prod_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hC).2 fun m => (pi_norm_le_iff_of_nonneg hC).2 fun q => ?_
    obtain ⟨p, b⟩ := q
    rw [Real.norm_eq_abs, abs_of_nonneg (hx0 m (p, b))]
    have h1 := Finset.single_le_sum (f := fun m => θ.1 m (p, true) + θ.1 m (p, false))
      (fun m _ => add_nonneg (hx0 m _) (hx0 m _)) (mem_univ m)
    have h2 : θ.1 m (p, b) ≤ θ.1 m (p, true) + θ.1 m (p, false) := by
      cases b
      · linarith [hx0 m (p, true)]
      · linarith [hx0 m (p, false)]
    have h3 := hx1 p
    have h4 := le_abs_self J.smax
    linarith
  · refine (pi_norm_le_iff_of_nonneg hC).2 fun m => (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hr0 m i)]
    have h1 := Finset.single_le_sum (f := fun m => θ.2.1 m i) (fun m _ => hr0 m i) (mem_univ m)
    have h3 := hr1 i
    have h4 := le_abs_self J.rmax
    linarith
  · refine (pi_norm_le_iff_of_nonneg hC).2 fun v => (pi_norm_le_iff_of_nonneg hC).2 fun k => ?_
    rw [Real.norm_eq_abs]
    by_cases hv : J.act v
    · have h1 : Vv v * θ.2.2 v 0 ≤ c := by
        refine le_trans ?_ hle
        exact Finset.single_le_sum (f := fun v => Vv v * θ.2.2 v 0)
          (fun w hw => mul_nonneg (hVv w).le ((hcone w).1 (mem_filter.mp hw).2).1)
          (mem_filter.mpr ⟨mem_univ v, hv⟩)
      have h2 : θ.2.2 v 0 ≤ c / Vv v := by
        rw [le_div_iff₀ (hVv v)]
        linarith
      have h3 : c / Vv v ≤ ∑ v, c / Vv v :=
        Finset.single_le_sum (f := fun v => c / Vv v)
          (fun w _ => div_nonneg hc (hVv w).le) (mem_univ v)
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : 0 ≤ 1 + J.kap)
      have h5 := abs_le_axis hkap hcone hv k
      linarith
    · rw [(hcone v).2 hv, Pi.zero_apply, abs_zero]
      exact hC

/-- A continuous function that is at least the coaxial potency attains its minimum on a nonempty
feasible set: a sublevel set in the feasible set is compact. -/
theorem attained_of_coaxial_le [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι]
    [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act]
    (hkap : 0 ≤ J.kap) (P L : Matrix κ κ ℝ) (tol : ℝ) (uobs : κ → ℝ) {Vv : υ → ℝ}
    (hVv : ∀ v, 0 < Vv v) (hne : (J.feasible P L tol uobs).Nonempty)
    {g : JointParams μ π ι υ → ℝ} (hg : Continuous g) (hle : ∀ θ, J.coaxialPotency Vv θ ≤ g θ) :
    ∃ θ ∈ J.feasible P L tol uobs, IsMinOn g (J.feasible P L tol uobs) θ := by
  obtain ⟨θ₀, h₀⟩ := hne
  have hclosed : IsClosed (J.feasible P L tol uobs) := (feasible_closedConvex J P L tol uobs).1
  have hcomp : IsCompact (J.feasible P L tol uobs ∩ {θ | g θ ≤ g θ₀}) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (hclosed.inter (isClosed_le hg continuous_const)) ?_
    refine (bounded_of_coaxial_le J hkap hVv
      ((coaxial_nonneg J hVv h₀.1).trans (hle θ₀))).subset ?_
    exact fun θ hθ => ⟨hθ.1.1, (hle θ).trans hθ.2⟩
  obtain ⟨θ, hθ, hmin⟩ := hcomp.exists_isMinOn ⟨θ₀, h₀, le_refl (g θ₀)⟩ hg.continuousOn
  refine ⟨θ, hθ.1, fun θ' hθ' => ?_⟩
  by_cases h : g θ' ≤ g θ₀
  · exact hmin ⟨hθ', h⟩
  · exact hθ.2.trans (not_le.mp h).le

end Model

end JointProgram

variable {κ μ π ι υ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι]
  [Fintype υ] [Fintype ν]

/-- **Theorem 5 (2), the joint program is convex.** For every opening `kap` of the cone, also for
`kap = 0`, the feasible set is closed and convex, and the viscous potency and the coaxial potency are
convex functions on it. -/
theorem joint_program_convex (J : JointModel κ μ π ι υ) [DecidablePred J.act]
    (P L : Matrix κ κ ℝ) (tol : ℝ) (uobs : κ → ℝ) {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v) :
    IsClosed (J.feasible P L tol uobs) ∧ Convex ℝ (J.feasible P L tol uobs) ∧
      ConvexOn ℝ (J.feasible P L tol uobs) (J.potency Vv) ∧
      ConvexOn ℝ (J.feasible P L tol uobs) (J.coaxialPotency Vv) := by
  have hf := JointProgram.feasible_closedConvex J P L tol uobs
  exact ⟨hf.1, hf.2, (JointProgram.potency_convexCont J hVv).1.subset (Set.subset_univ _) hf.2,
    (JointProgram.coaxial_convexCont J Vv).1.subset (Set.subset_univ _) hf.2⟩

/-- **Theorem 5 (2), the minima exist.** If the voxel volumes are positive and the feasible set
is not empty, then the viscous potency and the coaxial potency attain their minima on it. -/
theorem joint_program_attained (J : JointModel κ μ π ι υ) [DecidablePred J.act] (hkap : 0 ≤ J.kap)
    (P L : Matrix κ κ ℝ) (tol : ℝ) (uobs : κ → ℝ) {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v)
    (hne : (J.feasible P L tol uobs).Nonempty) :
    (∃ θ ∈ J.feasible P L tol uobs, IsMinOn (J.potency Vv) (J.feasible P L tol uobs) θ) ∧
      ∃ θ ∈ J.feasible P L tol uobs, IsMinOn (J.coaxialPotency Vv) (J.feasible P L tol uobs) θ :=
  ⟨JointProgram.attained_of_coaxial_le J hkap P L tol uobs hVv hne
      (JointProgram.potency_convexCont J hVv).2 (JointProgram.coaxial_le_potency J hVv),
    JointProgram.attained_of_coaxial_le J hkap P L tol uobs hVv hne
      (JointProgram.coaxial_convexCont J Vv).2 fun _ => le_rfl⟩

/-- **Theorem 5 (2) for the joint program.** The true parameters `θs` satisfy the caps and lie in the
misalignment cone, and the observations are `predict θs + R f + L η` with a frame offset `R f` and
standard Gaussian noise `η`. Outside an event of probability at most `exp (-t² / 2)` the feasible set
with the tolerance `√D_eff + t` is not empty, and the minimal potency `Imin` and the minimal coaxial
potency `Ipar` satisfy `0 ≤ Ipar ≤ Imin`, with equality for `kap = 0`. If `Imin > 0`, some active voxel
with nonzero true strain has the viscosity proxy `‖σ'₀,ᵥ‖ Δt / (2 ‖ε_v‖_F)` at most
`Δt ∑ V_v ‖σ'₀,ᵥ‖ / (2 Imin)`, and the same holds for `Ipar`. So the infimum of the proxy over the
active voxels is at most this bound. -/
theorem joint_program_ceiling (J : JointModel κ μ π ι υ) [DecidablePred J.act] (hkap : 0 ≤ J.kap)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (P : Matrix κ κ ℝ)
    (hP : IsPerpProj P (L⁻¹ * R)) (t : ℝ) (ht : 0 < t) {Vv sig : υ → ℝ} (hVv : ∀ v, 0 < Vv v)
    (hsig : ∀ v, J.act v → 0 < sig v) (dt : ℝ) (hdt : 0 < dt) (θs : JointParams μ π ι υ)
    (hθs : J.Admissible θs) (f : ν → ℝ) :
    let feas : (κ → ℝ) → Set (JointParams μ π ι υ) := fun η =>
      J.feasible P L (Real.sqrt (dEff R) + t) (J.predict θs + R *ᵥ f + L *ᵥ η)
    let X : ℝ := ∑ v ∈ univ.filter J.act, Vv v * sig v
    stdGauss κ {η | ¬ ∃ Imin Ipar : ℝ, IsLeast (J.potency Vv '' feas η) Imin ∧
        IsLeast (J.coaxialPotency Vv '' feas η) Ipar ∧ 0 ≤ Ipar ∧ Ipar ≤ Imin ∧
        (J.kap = 0 → Ipar = Imin) ∧
        (0 < Imin → ∃ v, J.act v ∧ 0 < frob θs.2.2 v ∧
          sig v * dt / (2 * frob θs.2.2 v) ≤ dt * X / (2 * Imin)) ∧
        (0 < Ipar → ∃ v, J.act v ∧ 0 < frob θs.2.2 v ∧
          sig v * dt / (2 * frob θs.2.2 v) ≤ dt * X / (2 * Ipar))} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  intro feas X
  refine (measure_mono ?_).trans (thm5_2_event_proof L hL R P hP t ht)
  intro η hbad
  by_contra hη
  have hη' : eNorm (P *ᵥ (L⁻¹ *ᵥ (L *ᵥ η))) ≤ Real.sqrt (dEff R) + t := not_lt.mp hη
  -- The projector removes the frame offset, so the true parameters are feasible.
  have hframe : P *ᵥ (L⁻¹ *ᵥ (R *ᵥ f)) = 0 :=
    (hP.2.2 _).2 ⟨f, by rw [mulVec_mulVec]⟩
  have hfit : θs ∈ feas η := by
    refine ⟨hθs, ?_⟩
    have he : J.predict θs + R *ᵥ f + L *ᵥ η - J.predict θs = R *ᵥ f + L *ᵥ η := by abel
    rw [he, mulVec_add, mulVec_add, hframe, zero_add]
    exact hη'
  obtain ⟨⟨θ₁, h₁, hmin₁⟩, θ₂, h₂, hmin₂⟩ :=
    joint_program_attained J hkap P L _ _ hVv ⟨θs, hfit⟩
  have hle : J.coaxialPotency Vv θ₂ ≤ J.potency Vv θ₁ :=
    (hmin₂ h₁).trans (JointProgram.coaxial_le_potency J hVv θ₁)
  have hoff (v : υ) := (hθs.2.2.2.2 v).2
  refine hbad ⟨J.potency Vv θ₁, J.coaxialPotency Vv θ₂,
    ⟨Set.mem_image_of_mem _ h₁, ?_⟩, ⟨Set.mem_image_of_mem _ h₂, ?_⟩,
    JointProgram.coaxial_nonneg J hVv h₂.1, hle, ?_, ?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hmin₁ hθ
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hmin₂ hθ
  · intro hk
    refine le_antisymm hle ((hmin₁ h₂).trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [thm5_2_kappa_zero_proof J.act θ₂.2.2 (hk ▸ h₂.1.2.2.2.2) v (mem_filter.mp hv).2]
  · intro hI
    exact thm5_2_proof J.act Vv sig hVv hsig dt hdt θs.2.2 hoff _ hI (hmin₁ hfit)
  · intro hI
    exact (thm5_2_coaxial_proof J.act Vv sig hVv hsig dt hdt θs.2.2 hoff _ hI (hmin₂ hfit) 1
      one_pos).1

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι] in
/-- The minimal coaxial moment is `2 mu` times the minimal coaxial potency. -/
theorem joint_program_moment (J : JointModel κ μ π ι υ) [DecidablePred J.act] (Vv : υ → ℝ)
    (S : Set (JointParams μ π ι υ)) {Ipar : ℝ} (hI : 0 < Ipar)
    (hmin : IsLeast (J.coaxialPotency Vv '' S) Ipar) {mu : ℝ} (hmu : 0 < mu) (dt X : ℝ) :
    IsLeast ((fun θ => ∑ v ∈ univ.filter J.act, 2 * mu * Vv v * θ.2.2 v 0) '' S) (2 * mu * Ipar) ∧
      mu * dt * X / (2 * mu * Ipar) = dt * X / (2 * Ipar) := by
  have h (θ : JointParams μ π ι υ) :
      ∑ v ∈ univ.filter J.act, 2 * mu * Vv v * θ.2.2 v 0 = 2 * mu * J.coaxialPotency Vv θ := by
    rw [JointModel.coaxialPotency, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  refine ⟨⟨?_, ?_⟩, by field_simp⟩
  · obtain ⟨θ, hθ, he⟩ := hmin.1
    exact ⟨θ, hθ, by rw [← he]; exact h θ⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    simp only [h]
    exact mul_le_mul_of_nonneg_left (hmin.2 ⟨θ, hθ, rfl⟩) (by positivity)

end MegathrustSlipGauge
