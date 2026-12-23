-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.WeakTools

/-!
# Linear combinations and restrictions of displacements, and the elastic energy
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set Matrix
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {Ω : Set Space} {F : Fault} {C : Space → Moduli}

/-- The value of a linear function at a linear combination. -/
private theorem linear_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V → ℝ}
    (hL : IsLinearMap ℝ L) (s : ι → ℝ) (x : ι → V) :
    L (∑ i, s i • x i) = ∑ i, s i * L (x i) := by
  have h := map_sum (hL.mk' L) (fun i => s i • x i) Finset.univ
  simp only [map_smul, IsLinearMap.mk'_apply, smul_eq_mul] at h
  exact h

/-- `e : f` is linear in `e`. -/
private theorem isLinearMap_ddot (f : Tensor) : IsLinearMap ℝ fun e : Tensor => ddot e f where
  map_add e₁ e₂ := by simp [ddot, add_mul, Finset.sum_add_distrib]
  map_smul c e := by simp [ddot, Finset.mul_sum, mul_assoc]

/-- `u · div Φ` is linear in `u`. -/
private theorem isLinearMap_dotDiv (Φ : Space → Tensor) (x : Space) :
    IsLinearMap ℝ fun u : Space => dotDiv u Φ x where
  map_add u₁ u₂ := by simp [dotDiv, add_mul, Finset.sum_add_distrib]
  map_smul c u := by simp [dotDiv, Finset.mul_sum, mul_assoc]

/-- `(g ⊗ n) : f` is linear in `g`. -/
private theorem isLinearMap_jump (n : Space) (f : Tensor) :
    IsLinearMap ℝ fun g : Space => ddot (fun i j => g i * n j) f where
  map_add g₁ g₂ := by simp [ddot, add_mul, Finset.sum_add_distrib]
  map_smul c g := by simp [ddot, Finset.mul_sum, mul_assoc]

/-- `e : C : f` is linear in `e`. -/
private theorem isLinearMap_energyForm_left (c : Moduli) (f : Tensor) :
    IsLinearMap ℝ fun e : Tensor => energyForm c e f where
  map_add e₁ e₂ := by simp [energyForm, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul a e := by simp [energyForm, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- `e : C : f` is linear in `f`. -/
private theorem isLinearMap_energyForm_right (c : Moduli) (e : Tensor) :
    IsLinearMap ℝ fun f : Tensor => energyForm c e f where
  map_add f₁ f₂ := by simp [energyForm, mul_add, Finset.sum_add_distrib]
  map_smul a f := by simp [energyForm, Finset.mul_sum, mul_left_comm]

/-- The product of two square integrable tensor fields is integrable. -/
private theorem integrable_ddot {μ : Measure Space} {E G : Space → Tensor} (hE : MemLp E 2 μ)
    (hG : MemLp G 2 μ) : Integrable (fun x => ddot (E x) (G x)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hE.eval i).eval j).integrable_mul ((hG.eval i).eval j)

/-- A test tensor field is square integrable on every set. -/
private theorem memLp_testTensor {U : Set Space} {Φ : Space → Tensor} (h : IsTestTensor U Φ)
    (V : Set Space) : MemLp Φ 2 (volume.restrict V) :=
  (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict V

/-- A function that is locally integrable on `Ω`, times a test function on `Ω`, is integrable. -/
private theorem integrable_mul_test {f χ : Space → ℝ} (hf : LocallyIntegrableOn f Ω)
    (hχ : IsTestFunction Ω χ) : Integrable fun x => f x * χ x := by
  have h1 : IntegrableOn f (tsupport χ) :=
    hf.integrableOn_compact_subset hχ.support hχ.compact
  have h2 : IntegrableOn (fun x => f x * χ x) (tsupport χ) :=
    h1.mul_continuousOn hχ.smooth.continuous.continuousOn hχ.compact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2
  exact subset_tsupport χ fun h => hx (by simp [h])

/-- The components of a locally integrable vector field are locally integrable. -/
private theorem locallyIntegrableOn_component {u : Space → Space} (hu : LocallyIntegrableOn u Ω)
    (i : Fin 3) : LocallyIntegrableOn (fun x => u x i) Ω := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hu x hx
  exact ⟨s, hs, Integrable.eval_piLp hint i⟩

/-- The product `u · div Φ` is integrable for a locally integrable `u` and a test tensor field. -/
private theorem integrable_dotDiv {u : Space → Space} (hu : LocallyIntegrableOn u Ω)
    {Φ : Space → Tensor} (hΦ : IsTestTensor Ω Φ) : Integrable fun x => dotDiv (u x) Φ x := by
  simp only [dotDiv_eq hΦ.smooth]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_mul_test (locallyIntegrableOn_component hu i) ((hΦ.component i j).pd j)

/-- The product of an integrable jump, the unit normal and a test tensor field is integrable on the
fault. -/
private theorem integrable_jumpTerm {g : Space → Space} (hg : Integrable g F.area)
    {Φ : Space → Tensor} (hΦ : IsTestTensor Ω Φ) :
    Integrable (fun x => ddot (fun i j => g x i * F.normal x j) (Φ x)) F.area := by
  have hn : ∀ j, MemLp (fun x => F.normal x j) ⊤ F.area := by
    intro j
    refine memLp_top_of_bound ?_ 1 ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        F.measurable_normal).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem F.measurable_surface fun x hx => ?_
      exact (PiLp.norm_apply_le (F.normal x) j).trans (F.norm_normal x hx).le
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hc := hΦ.component i j
  exact ((hg.eval_piLp i).mul_of_top_left (hn j)).mul_of_top_left
    (hc.smooth.continuous.memLp_top_of_hasCompactSupport hc.compact _)

/-- The integral of a linear combination of integrable functions. -/
private theorem integral_sum_mul {μ : Measure Space} {f : ι → Space → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (s : ι → ℝ) :
    ∫ x, ∑ i, s i * f i x ∂μ = ∑ i, s i * ∫ x, f i x ∂μ := by
  rw [integral_finsetSum _ fun i _ => (hf i).const_mul (s i)]
  simp only [integral_const_mul]

omit [Fintype ι] in
/-- Linear combinations of vector fields that are locally integrable on `Ω`. -/
private theorem locallyIntegrableOn_sum {u : ι → Space → Space}
    (hu : ∀ i, LocallyIntegrableOn (u i) Ω) (s : ι → ℝ) (T : Finset ι) :
    LocallyIntegrableOn (fun x => ∑ i ∈ T, s i • u i x) Ω := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using locallyIntegrableOn_zero
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hu a).smul (s a)).add ih

/-- A linear combination of finitely many displacements that tend to zero at infinity tends to zero
at infinity. -/
private theorem decay_sum {μ : Measure Space} {u : ι → Space → Space}
    (hu : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᵐ x ∂μ, R ≤ ‖x‖ → ‖u i x‖ ≤ ε) (s : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, ∀ᵐ x ∂μ, R ≤ ‖x‖ → ‖∑ i, s i • u i x‖ ≤ ε := by
  have hS : 0 ≤ ∑ i, |s i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hδ : 0 < ε / (∑ i, |s i| + 1) := by positivity
  choose R hR using fun i => hu i _ hδ
  refine ⟨∑ i, |R i|, ?_⟩
  filter_upwards [ae_all_iff.2 hR] with x hx hle
  have hb : ∀ i, ‖u i x‖ ≤ ε / (∑ i, |s i| + 1) := fun i => hx i <|
    (le_abs_self _).trans <|
      (Finset.single_le_sum (fun k _ => abs_nonneg (R k)) (Finset.mem_univ i)).trans hle
  calc ‖∑ i, s i • u i x‖ ≤ ∑ i, |s i| * (ε / (∑ i, |s i| + 1)) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i, |s i|) * (ε / (∑ i, |s i| + 1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, |s i| + 1) * (ε / (∑ i, |s i| + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- For a symmetric tensor the symmetric gradient can be replaced by the gradient. -/
private theorem ddot_symGrad (φ : Space → Space) (x : Space) {e : Tensor}
    (he : ∀ i j, e i j = e j i) :
    ddot (symGrad φ x) e = ∑ i, ∑ j, pd j (fun y => φ y i) x * e i j := by
  simp only [ddot, symGrad, Fin.sum_univ_three]
  rw [he 1 0, he 2 0, he 2 1]
  ring

/-- The components of a smooth vector field with compact support are test functions. -/
private theorem isTestFunction_component {U : Set Space} {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (i : Fin 3) :
    IsTestFunction U fun x => φ x i where
  smooth := contDiff_euclidean.1 hφ i
  compact := hc.comp_left (g := fun v : Space => v i) rfl
  support := (tsupport_comp_subset (g := fun v : Space => v i) rfl φ).trans hs

/-- The energy of the isotropic tensor by the traces and the products of the components. -/
private theorem energyForm_isotropic (lam mu : ℝ) (e : Tensor) (he : ∀ i j, e i j = e j i) :
    energyForm (isotropic lam mu) e e =
      lam * (e 0 0 + e 1 1 + e 2 2) ^ 2 + 2 * mu * ddot e e := by
  simp only [energyForm, isotropic, ddot, Fin.sum_univ_three]
  rw [he 1 0, he 2 0, he 2 1]
  simp
  ring

/-- Linear combinations of displacements of finite energy. -/
theorem isDisplacement_sum {u g : ι → Space → Space} {E : ι → Space → Tensor}
    (hu : ∀ i, IsDisplacement Ω F (u i) (E i) (g i)) (s : ι → ℝ) :
    IsDisplacement Ω F (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
      (fun x => ∑ i, s i • g i x) := by
  refine ⟨locallyIntegrableOn_sum (fun i => (hu i).locallyIntegrable) s _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i j
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [(hu k).symm x i j]
  · exact memLp_finsetSum _ fun i _ => (hu i).square_integrable.const_smul (s i)
  · exact fun ε hε => decay_sum (fun i => (hu i).decay) s hε
  · exact integrable_finsetSum _ fun i _ => (hu i).integrable_jump.smul (s i)
  · intro Φ hΦ
    have h1 : ∀ x, ddot (∑ i, s i • E i x) (Φ x) = ∑ i, s i * ddot (E i x) (Φ x) :=
      fun x => linear_sum (isLinearMap_ddot (Φ x)) s fun i => E i x
    have h2 : ∀ x, dotDiv (∑ i, s i • u i x) Φ x = ∑ i, s i * dotDiv (u i x) Φ x :=
      fun x => linear_sum (isLinearMap_dotDiv Φ x) s fun i => u i x
    have h3 : ∀ x, ddot (fun a b => (∑ i, s i • g i x) a * F.normal x b) (Φ x) =
        ∑ i, s i * ddot (fun a b => g i x a * F.normal x b) (Φ x) :=
      fun x => linear_sum (isLinearMap_jump (F.normal x) (Φ x)) s fun i => g i x
    simp only [h1, h2, h3]
    rw [integral_sum_mul fun i => integrable_ddot (hu i).square_integrable (memLp_testTensor hΦ _),
      integral_sum_mul fun i => (integrable_dotDiv (hu i).locallyIntegrable hΦ).integrableOn,
      integral_sum_mul fun i => integrable_jumpTerm (hu i).integrable_jump hΦ,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, (hu i).green Φ hΦ, mul_neg]

/-- The difference of two displacements of finite energy. -/
theorem IsDisplacement.sub {u v g h : Space → Space} {E G : Space → Tensor}
    (hu : IsDisplacement Ω F u E g) (hv : IsDisplacement Ω F v G h) :
    IsDisplacement Ω F (fun x => u x - v x) (fun x => E x - G x) (fun x => g x - h x) := by
  have h := isDisplacement_sum (ι := Fin 2) (Ω := Ω) (F := F) (u := ![u, v]) (E := ![E, G])
    (g := ![g, h]) (Fin.forall_fin_two.2 ⟨hu, hv⟩) ![1, -1]
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- A displacement of the whole space is a displacement of the half-space, with the same strain and
the same jump. -/
theorem IsDisplacement.restrict_halfSpace {u g : Space → Space} {E : Space → Tensor}
    (hu : IsDisplacement univ F u E g) : IsDisplacement halfSpace F u E g := by
  have hsub : F.cut halfSpace ⊆ F.cut univ := sdiff_subset_sdiff_left (subset_univ _)
  have hle : volume.restrict (F.cut halfSpace) ≤ volume.restrict (F.cut univ) :=
    Measure.restrict_mono hsub le_rfl
  have hmeas : MeasurableSet (F.cut univ) := MeasurableSet.univ.diff isClosed_closure.measurableSet
  refine ⟨hu.locallyIntegrable.mono_set (subset_univ _), hu.symm,
    hu.square_integrable.mono_measure hle, ?_, hu.integrable_jump, ?_⟩
  · intro ε hε
    obtain ⟨R, hR⟩ := hu.decay ε hε
    exact ⟨R, ae_mono hle hR⟩
  · intro Φ hΦ
    have hout : ∀ x ∈ F.cut univ \ F.cut halfSpace, x ∉ tsupport Φ :=
      fun x hx h => hx.2 ⟨hΦ.support h, hx.1.2⟩
    rw [← hu.green Φ ⟨hΦ.smooth, hΦ.compact, subset_univ _, hΦ.symm⟩]
    congr 1
    · refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub fun x hx => ?_).symm
      simp [ddot, image_eq_zero_of_notMem_tsupport (hout x hx)]
    · refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub fun x hx => ?_).symm
      have h0 : fderiv ℝ Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hout x hx (tsupport_fderiv_subset ℝ h)
      simp [dotDiv, h0]

/-- A smooth vector field with compact support in the cut domain is a displacement without a jump. -/
theorem isDisplacement_of_test {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ F.cut Ω) : IsDisplacement Ω F φ (symGrad φ) 0 := by
  have ht := isTestFunction_component hφ hc hs
  have hzero : ∀ x, x ∉ F.cut Ω → φ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  have hpd : ∀ x, x ∉ F.cut Ω → ∀ i j, pd j (fun y => φ y i) x = 0 := fun x hx i j =>
    image_eq_zero_of_notMem_tsupport (f := pd j fun y => φ y i) fun h =>
      hx (((ht i).pd j).support h)
  refine ⟨hφ.continuous.locallyIntegrable.locallyIntegrableOn _, ?_, ?_, ?_, integrable_zero _ _ _,
    ?_⟩
  · intro x i j
    simp only [symGrad, add_comm]
  · refine MemLp.of_eval fun i => MemLp.of_eval fun j => ?_
    have h1 := (ht i).pd j
    have h2 := (ht j).pd i
    have h3 := ((h1.smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      h1.compact).add
        (h2.smooth.continuous.memLp_of_hasCompactSupport h2.compact)).const_mul (1 / 2)
    refine (h3.restrict (F.cut Ω)).ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [symGrad, Pi.add_apply]
    ring
  · intro ε hε
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine ⟨R + 1, Filter.Eventually.of_forall fun x hx => ?_⟩
    have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := mem_closedBall_zero_iff.1 (hR h)
      linarith
    simpa [hx0] using hε.le
  · intro Φ hΦ
    have h1 : ∫ x in F.cut Ω, ddot (symGrad φ x) (Φ x) = ∫ x, ddot (symGrad φ x) (Φ x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [ddot, symGrad, hpd x hx]
    have h2 : ∫ x in F.cut Ω, dotDiv (φ x) Φ x = ∫ x, dotDiv (φ x) Φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [dotDiv, hzero x hx]
    have i1 : ∀ i j, Integrable fun x => pd j (fun y => φ y i) x * Φ x i j := fun i j =>
      integrable_mul_test (Ω := Ω)
        (((ht i).pd j).smooth.continuous.locallyIntegrable.locallyIntegrableOn _) (hΦ.component i j)
    have i2 : ∀ i j, Integrable fun x => φ x i * pd j (fun y => Φ y i j) x := fun i j =>
      integrable_mul_test (Ω := Ω)
        ((ht i).smooth.continuous.locallyIntegrable.locallyIntegrableOn _) ((hΦ.component i j).pd j)
    rw [h1, h2]
    simp only [ddot_symGrad φ _ (hΦ.symm _), dotDiv_eq hΦ.smooth]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j,
      ← Finset.sum_add_distrib]
    have h3 : ∀ i, (∫ x, ∑ j, pd j (fun y => φ y i) x * Φ x i j) +
        ∫ x, ∑ j, φ x i * pd j (fun y => Φ y i j) x = 0 := by
      intro i
      rw [integral_finsetSum _ fun j _ => i1 i j, integral_finsetSum _ fun j _ => i2 i j,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_mul_pd (ht i).smooth (hΦ.component i j) j, add_neg_cancel]
    simp [h3, ddot]

/-- The energy product of two square integrable strains is integrable. -/
theorem integrable_energyForm (hC : IsElasticityTensor Ω C) {E G : Space → Tensor}
    (hE : MemLp E 2 (volume.restrict (F.cut Ω))) (hG : MemLp G 2 (volume.restrict (F.cut Ω))) :
    Integrable (fun x => energyForm (C x) (E x) (G x)) (volume.restrict (F.cut Ω)) := by
  obtain ⟨B, hB⟩ := hC.bounded
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  have hm : Measurable fun x => C x i j k l :=
    measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1
      (measurable_pi_iff.1 hC.measurable i) j) k) l
  have h1 := (((hE.eval i).eval j).integrable_mul ((hG.eval k).eval l)).bdd_mul
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hB x i j k l)
  simpa only [mul_assoc, Pi.mul_apply] using h1

/-- The energy of a linear combination is the quadratic form of the stiffness matrix. -/
theorem integral_energyForm_sum (hC : IsElasticityTensor Ω C) {E : ι → Space → Tensor}
    (hE : ∀ i, MemLp (E i) 2 (volume.restrict (F.cut Ω))) (s : ι → ℝ) :
    ∫ x in F.cut Ω, energyForm (C x) (∑ i, s i • E i x) (∑ i, s i • E i x) =
      s ⬝ᵥ (stiffness Ω F C E *ᵥ s) := by
  have h1 : ∀ x, energyForm (C x) (∑ i, s i • E i x) (∑ i, s i • E i x) =
      ∑ i, s i * ∑ j, s j * energyForm (C x) (E i x) (E j x) := by
    intro x
    rw [linear_sum (isLinearMap_energyForm_left (C x) (∑ i, s i • E i x)) s fun i => E i x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linear_sum (isLinearMap_energyForm_right (C x) (E i x)) s fun j => E j x]
  have h2 := fun i j => integrable_energyForm hC (hE i) (hE j)
  simp only [h1]
  rw [integral_sum_mul fun i => integrable_finsetSum _ fun j _ => (h2 i j).const_mul (s j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_mul fun j => h2 i j]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A symmetric square integrable strain with energy zero on a measurable set `D` vanishes there. -/
theorem strain_ae_eq_zero_of_energy (hC : IsElasticityTensor Ω C) {E : Space → Tensor}
    (hsymm : ∀ x i j, E x i j = E x j i) (hE : MemLp E 2 (volume.restrict (F.cut Ω))) {D : Set Space}
    (hD : MeasurableSet D) (hDΩ : D ⊆ F.cut Ω)
    (h : ∫ x in D, energyForm (C x) (E x) (E x) = 0) : ∀ᵐ x ∂volume.restrict D, E x = 0 := by
  obtain ⟨c, hc, hpos⟩ := hC.positive
  have hnn : ∀ x, 0 ≤ ddot (E x) (E x) := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hle : ∀ x ∈ D, c * ddot (E x) (E x) ≤ energyForm (C x) (E x) (E x) :=
    fun x hx => hpos x (hDΩ hx).1 (E x) (hsymm x)
  have hint : IntegrableOn (fun x => energyForm (C x) (E x) (E x)) D :=
    IntegrableOn.mono_set (integrable_energyForm hC hE hE) hDΩ
  have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hD fun x hx =>
    (mul_nonneg hc.le (hnn x)).trans (hle x hx)) hint).1 h
  filter_upwards [h0, ae_restrict_mem hD] with x hx hxD
  have h1 : ddot (E x) (E x) = 0 := by
    have h2 := hle x hxD
    rw [hx] at h2
    exact le_antisymm (nonpos_of_mul_nonpos_right h2 hc) (hnn x)
  funext i j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (E x i j)).1 h1 i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg (E x i j)).1 h3 j (Finset.mem_univ j))

/-- The isotropic tensor with `mu > 0` and `3 lam + 2 mu > 0` is an elasticity tensor. -/
theorem isElasticityTensor_isotropic (Ω : Set Space) {lam mu : ℝ} (hmu : 0 < mu)
    (hlam : 0 < 3 * lam + 2 * mu) : IsElasticityTensor Ω fun _ => isotropic lam mu := by
  refine ⟨measurable_const, ?_, ?_, ?_, min (2 * mu) (3 * lam + 2 * mu), by positivity, ?_⟩
  · intro x i j k l
    simp only [isotropic, eq_comm (a := k) (b := i), eq_comm (a := l) (b := j),
      eq_comm (a := k) (b := j), eq_comm (a := l) (b := i)]
    ring
  · intro x i j k l
    simp only [isotropic, eq_comm (a := j) (b := i)]
    ring
  · obtain ⟨B, hB⟩ := (finite_range fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      |isotropic lam mu p.1 p.2.1 p.2.2.1 p.2.2.2|).bddAbove
    exact ⟨B, fun _ i j k l => hB ⟨(i, j, k, l), rfl⟩⟩
  · intro x _ e he
    rw [energyForm_isotropic lam mu e he]
    have htr : (e 0 0 + e 1 1 + e 2 2) ^ 2 ≤ 3 * ddot e e := by
      simp only [ddot, Fin.sum_univ_three]
      nlinarith [sq_nonneg (e 0 0 - e 1 1), sq_nonneg (e 0 0 - e 2 2), sq_nonneg (e 1 1 - e 2 2),
        mul_self_nonneg (e 0 1), mul_self_nonneg (e 0 2), mul_self_nonneg (e 1 2),
        mul_self_nonneg (e 1 0), mul_self_nonneg (e 2 0), mul_self_nonneg (e 2 1)]
    have hsq := sq_nonneg (e 0 0 + e 1 1 + e 2 2)
    have hdd : 0 ≤ ddot e e := by linarith
    rcases le_total 0 lam with hl | hl
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_left (2 * mu) (3 * lam + 2 * mu)) hdd,
        mul_nonneg hl hsq]
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_right (2 * mu) (3 * lam + 2 * mu)) hdd,
        mul_le_mul_of_nonpos_left htr hl]

end MegathrustSlipGauge
