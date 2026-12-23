-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.ContinuumLinear
public import MegathrustSlipGauge.Proofs.NavierContinuation
public import MegathrustSlipGauge.Proofs.Rigid
public import MegathrustSlipGauge.Proofs.Elastic

/-!
# Theorem 1 (1) and (2) for the continuum

The energy `sᵀ K s` is the elastic energy of the displacement `∑ s_i u_i`. If it is zero, this
displacement has no strain, so it is a rigid motion of the connected cut domain, it has no jump, and
`s = 0`. For part (2) the whole-space displacement, restricted to the half-space, is compared with the
half-space displacement: the difference has no jump, so its energy adds up. The energy of the
whole-space displacement in the region `z < 0` is positive by unique continuation.
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Algebra of the energy product and of the jumps -/

omit [DecidableEq ι] in
/-- The jump of a linear combination. -/
theorem slipJump_sum (F : Fault) (ψ : ι → Space → ℝ) (s : ι → ℝ) :
    (fun x => ∑ i, s i • slipJump F (ψ i) x) = slipJump F fun x => ∑ i, s i * ψ i x := by
  funext x
  simp only [slipJump, smul_neg, smul_smul, Finset.sum_neg_distrib, Finset.sum_smul]

/-- If the jump of a slip vanishes almost everywhere on the fault, the slip does. -/
theorem slip_ae_eq_zero (F : Fault) {ψ : Space → ℝ} (h : ∀ᵐ x ∂F.area, slipJump F ψ x = 0) :
    ∀ᵐ x ∂F.area, ψ x = 0 := by
  filter_upwards [h, ae_restrict_mem F.measurable_surface] with x hx hxF
  have h1 : F.thrust x ≠ 0 := fun h0 => by simpa [h0] using F.norm_thrust x hxF
  simpa [slipJump, h1] using hx

theorem energyForm_comm {C : Moduli} (h : ∀ i j k l, C i j k l = C k l i j) (e f : Tensor) :
    energyForm C e f = energyForm C f e := by
  have h1 : ∀ e f : Tensor, energyForm C e f =
      ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), C p.1.1 p.1.2 p.2.1 p.2.2 * e p.1.1 p.1.2 * f p.2.1 p.2.2 :=
    fun e f => by simp only [energyForm, Fintype.sum_prod_type]
  rw [h1, h1]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [h p.1.1 p.1.2 p.2.1 p.2.2]
  ring

omit [DecidableEq ι] in
theorem energyForm_sum_left (C : Moduli) (s : ι → ℝ) (e : ι → Tensor) (f : Tensor) :
    energyForm C (∑ i, s i • e i) f = ∑ i, s i * energyForm C (e i) f := by
  simp only [energyForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    Fin.sum_univ_three, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem energyForm_add_left (C : Moduli) (e e' f : Tensor) :
    energyForm C (e + e') f = energyForm C e f + energyForm C e' f := by
  simp only [energyForm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

theorem energyForm_sub_left (C : Moduli) (e e' f : Tensor) :
    energyForm C (e - e') f = energyForm C e f - energyForm C e' f := by
  have h := energyForm_add_left C (e - e') e' f
  rw [sub_add_cancel] at h
  linarith

theorem IsElasticityTensor.energyForm_nonneg {Ω : Set Space} {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) {x : Space} (hx : x ∈ Ω) {e : Tensor} (he : ∀ i j, e i j = e j i) :
    0 ≤ energyForm (C x) e e := by
  obtain ⟨c, hc, h⟩ := hC.positive
  refine le_trans (mul_nonneg hc.le ?_) (h x hx e he)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

omit [DecidableEq ι] in
theorem sum_strain_symm {E : ι → Space → Tensor} (h : ∀ k x i j, E k x i j = E k x j i) (s : ι → ℝ)
    (x : Space) (i j : Fin 3) : (∑ k, s k • E k x) i j = (∑ k, s k • E k x) j i := by
  simp only [Finset.sum_apply, Pi.smul_apply, h _ x i j]

/-- For test tensor fields in the cut domain Green's formula defines the weak strain. -/
theorem IsDisplacement.weak_strain {Ω : Set Space} {F : Fault} {u g : Space → Space}
    {E : Space → Tensor} (hu : IsDisplacement Ω F u E g) {Φ : Space → Tensor}
    (hΦ : IsTestTensor (F.cut Ω) Φ) :
    (∫ x in F.cut Ω, ddot (E x) (Φ x)) + ∫ x in F.cut Ω, dotDiv (u x) Φ x = 0 := by
  rw [hu.green Φ ⟨hΦ.smooth, hΦ.compact, hΦ.support.trans sdiff_subset, hΦ.symm⟩, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem F.measurable_surface] with x hx
  have h1 : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => (hΦ.support h).2 (subset_closure hx)
  simp [h1, ddot]

omit [DecidableEq ι] in
/-- A linear combination of displacements with independent slips and without strain is trivial. -/
theorem coefficients_eq_zero {Ω : Set Space} (hΩ : IsOpen Ω) {F : Fault} (hF : F.surface ⊆ Ω)
    (hcut : IsConnected (F.cut Ω)) {ψ : ι → Space → ℝ} (hψ : IsIndependentSlip F ψ)
    {u : ι → Space → Space} {E : ι → Space → Tensor}
    (hu : ∀ i, IsDisplacement Ω F (u i) (E i) (slipJump F (ψ i))) {s : ι → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (F.cut Ω), ∑ i, s i • E i x = 0) : s = 0 := by
  have h1 := isDisplacement_sum hu s
  rw [slipJump_sum] at h1
  exact hψ s (slip_ae_eq_zero F (h1.jump_eq_zero hΩ hF hcut h))

omit [Fintype ι] [DecidableEq ι] in
theorem stiffness_isHermitian {Ω : Set Space} (F : Fault) {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) (E : ι → Space → Tensor) : (stiffness Ω F C E).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, stiffness]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => energyForm_comm (hC.major x) _ _)

omit [DecidableEq ι] in
/-- Linear combinations of equilibrium displacements. -/
theorem isEquilibrium_sum {Ω : Set Space} {F : Fault} {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) {u g : ι → Space → Space} {E : ι → Space → Tensor}
    (hu : ∀ i, IsEquilibrium Ω F C (u i) (E i) (g i)) (s : ι → ℝ) :
    IsEquilibrium Ω F C (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
      (fun x => ∑ i, s i • g i x) where
  toIsDisplacement := isDisplacement_sum (fun i => (hu i).toIsDisplacement) s
  virtual_work v G hv := by
    simp only [energyForm_sum_left]
    rw [integral_finsetSum _ fun i _ =>
      (integrable_energyForm hC (hu i).square_integrable hv.square_integrable).const_mul (s i)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hu i).virtual_work v G hv, mul_zero]

/-! ### The three theorems -/

omit [DecidableEq ι] in
/-- **Theorem 1 (1) for the continuum.** Let `C` be an elasticity tensor on the open set `Ω`, let the
fault `Γ` lie in `Ω`, and let the cut domain `Ω \ closure Γ` be connected. Let `ψ i` be linearly
independent slip functions, and let `u i` be displacements of finite energy with the strains `E i`
and the jumps `-ψ i e`. Then the energy stiffness matrix `K` is symmetric and positive definite. For
every `s` the field `∑ s_i u_i` is a displacement with the jump `-∑ s_i ψ_i e`, and its elastic
energy is `½ sᵀ K s`. If all `u i` are equilibrium displacements, then `∑ s_i u_i` is one, too. -/
theorem continuum_stiffness_posDef {Ω : Set Space} (hΩ : IsOpen Ω) (F : Fault) (hF : F.surface ⊆ Ω)
    (hcut : IsConnected (F.cut Ω)) {C : Space → Moduli} (hC : IsElasticityTensor Ω C)
    {ψ : ι → Space → ℝ} (hψ : IsIndependentSlip F ψ) {u : ι → Space → Space}
    {E : ι → Space → Tensor} (hu : ∀ i, IsDisplacement Ω F (u i) (E i) (slipJump F (ψ i))) :
    (stiffness Ω F C E).PosDef ∧
      ∀ s : ι → ℝ, IsDisplacement Ω F (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
          (slipJump F fun x => ∑ i, s i * ψ i x) ∧
        1 / 2 * ∫ x in F.cut Ω, energyForm (C x) (∑ i, s i • E i x) (∑ i, s i • E i x) =
          1 / 2 * (s ⬝ᵥ (stiffness Ω F C E *ᵥ s)) ∧
        ((∀ i, IsEquilibrium Ω F C (u i) (E i) (slipJump F (ψ i))) →
          IsEquilibrium Ω F C (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
            (slipJump F fun x => ∑ i, s i * ψ i x)) := by
  have hE := fun i => (hu i).square_integrable
  have hsum : ∀ s : ι → ℝ, IsDisplacement Ω F (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
      (slipJump F fun x => ∑ i, s i * ψ i x) := fun s => by
    have h1 := isDisplacement_sum hu s
    rwa [slipJump_sum] at h1
  have hmeas : MeasurableSet (F.cut Ω) := hΩ.measurableSet.diff isClosed_closure.measurableSet
  refine ⟨PosDef.of_dotProduct_mulVec_pos (stiffness_isHermitian F hC E) fun s hs => ?_,
    fun s => ⟨hsum s, by rw [integral_energyForm_sum hC hE s], fun heq => ?_⟩⟩
  · rw [star_trivial, ← integral_energyForm_sum hC hE s]
    have hsymm := sum_strain_symm (fun k => (hu k).symm) s
    refine lt_of_le_of_ne (setIntegral_nonneg hmeas fun x hx =>
      hC.energyForm_nonneg hx.1 (hsymm x)) fun h0 => hs ?_
    exact coefficients_eq_zero hΩ hF hcut hψ hu
      (strain_ae_eq_zero_of_energy hC hsymm (hsum s).square_integrable hmeas Subset.rfl h0.symm)
  · have h1 := isEquilibrium_sum hC heq s
    rwa [slipJump_sum] at h1

omit [Fintype ι] [DecidableEq ι] in
/-- **The stiffness matrix does not depend on the choice of the equilibrium displacements.** Two
equilibrium displacements with the same jump have the same strain almost everywhere. -/
theorem continuum_stiffness_unique {Ω : Set Space} (hΩ : IsOpen Ω) (F : Fault) {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) {g : ι → Space → Space} {u u' : ι → Space → Space}
    {E E' : ι → Space → Tensor} (hu : ∀ i, IsEquilibrium Ω F C (u i) (E i) (g i))
    (hu' : ∀ i, IsEquilibrium Ω F C (u' i) (E' i) (g i)) :
    (∀ i, E i =ᵐ[volume.restrict (F.cut Ω)] E' i) ∧ stiffness Ω F C E = stiffness Ω F C E' := by
  have hmeas : MeasurableSet (F.cut Ω) := hΩ.measurableSet.diff isClosed_closure.measurableSet
  have key : ∀ i, E i =ᵐ[volume.restrict (F.cut Ω)] E' i := fun i => by
    have hd : IsDisplacement Ω F (fun x => u i x - u' i x) (fun x => E i x - E' i x) 0 := by
      have h1 := (hu i).toIsDisplacement.sub (hu' i).toIsDisplacement
      simp only [sub_self] at h1
      exact h1
    have h1 := (hu i).virtual_work _ _ hd
    have h2 := (hu' i).virtual_work _ _ hd
    have h3 : ∫ x in F.cut Ω, energyForm (C x) (E i x - E' i x) (E i x - E' i x) = 0 := by
      simp only [energyForm_sub_left (C _) (E i _)]
      rw [integral_sub (integrable_energyForm hC (hu i).square_integrable hd.square_integrable)
        (integrable_energyForm hC (hu' i).square_integrable hd.square_integrable), h1, h2, sub_zero]
    filter_upwards [strain_ae_eq_zero_of_energy hC hd.symm hd.square_integrable hmeas Subset.rfl h3]
      with x hx
    exact sub_eq_zero.1 hx
  refine ⟨key, ?_⟩
  ext i j
  refine integral_congr_ae ?_
  filter_upwards [key i, key j] with x hi hj
  rw [hi, hj]

/-- **Theorem 1 (2) for the continuum.** Let `lam` and `mu` be constant isotropic moduli with
`mu > 0` and `3 lam + 2 mu > 0`, and let the complement of `closure Γ` in the space be connected. Let
`ψ i` be linearly independent slip functions with `ψ i ≥ 0` on `Γ`. Let `u i` be equilibrium
displacements of the whole space and `v i` equilibrium displacements of the half-space `z > 0`, both
with the jumps `-ψ i e`.
Then the difference `K_WS - K_HS` of the two stiffness matrices is positive definite, and every
diagonal entry of `A⁻¹ K` is strictly smaller for the half-space, where `A_i = ∫_Γ ψ_i`. -/
theorem continuum_softening (F : Fault) (hcut : IsConnected (F.cut univ)) {lam mu : ℝ} (hmu : 0 < mu)
    (hlam : 0 < 3 * lam + 2 * mu) {ψ : ι → Space → ℝ} (hψ : IsIndependentSlip F ψ)
    (hψ0 : ∀ i, ∀ x ∈ F.surface, 0 ≤ ψ i x) {u v : ι → Space → Space} {E G : ι → Space → Tensor}
    (hu : ∀ i, IsEquilibrium univ F (fun _ => isotropic lam mu) (u i) (E i) (slipJump F (ψ i)))
    (hv : ∀ i, IsEquilibrium halfSpace F (fun _ => isotropic lam mu) (v i) (G i)
      (slipJump F (ψ i))) :
    (stiffness univ F (fun _ => isotropic lam mu) E -
        stiffness halfSpace F (fun _ => isotropic lam mu) G).PosDef ∧
      ∀ i, basisAvg (fun i => ∫ x, ψ i x ∂F.area)
          (stiffness halfSpace F (fun _ => isotropic lam mu) G) i i <
        basisAvg (fun i => ∫ x, ψ i x ∂F.area)
          (stiffness univ F (fun _ => isotropic lam mu) E) i i := by
  have hC := fun Ω => isElasticityTensor_isotropic Ω hmu hlam
  have hF : F.surface ⊆ univ := subset_univ _
  have hEu := fun i => (hu i).toIsDisplacement
  have hEv := fun i => (hv i).toIsDisplacement
  have hE := fun i => (hEu i).square_integrable
  have hG := fun i => (hEv i).square_integrable
  have hhalf : IsOpen halfSpace :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  let low : Set Space := {x | x 2 < 0}
  have hlow : IsOpen low :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
  have hmH : MeasurableSet (F.cut halfSpace) :=
    hhalf.measurableSet.diff isClosed_closure.measurableSet
  have hoL : IsOpen (F.cut low) := hlow.sdiff isClosed_closure
  have hLU : F.cut low ⊆ F.cut univ := sdiff_subset_sdiff_left (subset_univ _)
  -- the region below the free surface contains a point of the cut domain
  have hneL : (F.cut low).Nonempty := by
    obtain ⟨z₀, hz, hb⟩ := F.buried
    refine ⟨EuclideanSpace.single 2 (-1), by simp [low], fun hx => ?_⟩
    have h1 : closure F.surface ⊆ {x : Space | z₀ ≤ x 2} := closure_minimal hb
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have h2 : z₀ ≤ (EuclideanSpace.single 2 (-1 : ℝ) : Space) 2 := h1 hx
    simp at h2
    linarith
  -- the plane `z = 0` has volume zero
  have hplane : volume {x : Space | x 2 = 0} = 0 := by
    have h1 : (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap) ≠
        ⊤ := fun h => by
      have h2 : (EuclideanSpace.single 2 (1 : ℝ) : Space) ∈ LinearMap.ker
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap := h ▸ trivial
      simp at h2
    exact Measure.addHaar_submodule volume _ h1
  have hset : F.cut univ =ᵐ[volume] (F.cut halfSpace ∪ F.cut low : Set Space) := by
    refine Filter.EventuallyLE.antisymm ?_ (Filter.Eventually.of_forall
      (union_subset (sdiff_subset_sdiff_left (subset_univ _)) hLU))
    have h1 : ∀ᵐ x : Space, x 2 ≠ 0 := by
      rw [ae_iff]
      simpa using hplane
    filter_upwards [h1] with x hx hxU
    rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inr ⟨h, hxU.2⟩
    · exact Or.inl ⟨h, hxU.2⟩
  have hdisj : Disjoint (F.cut halfSpace) (F.cut low) :=
    Set.disjoint_left.2 fun x h1 h2 => by
      have h3 : 0 < x 2 := h1.1
      have h4 : x 2 < 0 := h2.1
      linarith
  have hsymm : ∀ s : ι → ℝ, ∀ x i j, (∑ k, s k • E k x) i j = (∑ k, s k • E k x) j i :=
    fun s => sum_strain_symm (fun k => (hEu k).symm) s
  have hsumU := fun s : ι → ℝ => isDisplacement_sum hEu s
  have hint := fun s : ι → ℝ =>
    integrable_energyForm (hC univ) (hsumU s).square_integrable (hsumU s).square_integrable
  -- the area integrals of the slip functions are positive
  have hA : ∀ i, 0 < ∫ x, ψ i x ∂F.area := fun i => by
    have hmem : ∀ᵐ x ∂F.area, x ∈ F.surface := ae_restrict_mem F.measurable_surface
    have hψi : Integrable (ψ i) F.area := by
      have h1 : Integrable (fun x => -inner ℝ (slipJump F (ψ i) x) (F.thrust x)) F.area := by
        refine (Integrable.mono' (hEu i).integrable_jump.norm
          ((hEu i).integrable_jump.aestronglyMeasurable.inner
            F.measurable_thrust.aestronglyMeasurable) ?_).neg
        filter_upwards [hmem] with x hx
        exact (norm_inner_le_norm _ _).trans (by rw [F.norm_thrust x hx, mul_one])
      refine h1.congr ?_
      filter_upwards [hmem] with x hx
      simp [slipJump, inner_smul_left, F.norm_thrust x hx]
    have h0 : 0 ≤ᵐ[F.area] ψ i := by
      filter_upwards [hmem] with x hx
      exact hψ0 i x hx
    refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h1 => ?_
    have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 hψi).1 h1.symm
    have h3 := hψ (Pi.single i 1) (by
      filter_upwards [h2] with x hx
      simpa [Pi.single_apply] using hx)
    simpa using congrFun h3 i
  refine thm1_2_proof _ _ (stiffness_isHermitian F (hC _) G) (stiffness_isHermitian F (hC _) E)
    (fun s => ∫ x in F.cut halfSpace, energyForm (isotropic lam mu) (∑ i, s i • E i x)
      (∑ i, s i • E i x))
    (fun s => ∫ x in F.cut low, energyForm (isotropic lam mu) (∑ i, s i • E i x)
      (∑ i, s i • E i x)) (fun s => ?_) (fun s => ?_) (fun s hs => ?_) _ hA
  · -- the principle of minimum potential energy
    rw [← integral_energyForm_sum (hC halfSpace) hG s]
    have hvs := isEquilibrium_sum (hC halfSpace) hv s
    have hus := (hsumU s).restrict_halfSpace
    have hd : IsDisplacement halfSpace F (fun x => ∑ i, s i • u i x - ∑ i, s i • v i x)
        (fun x => ∑ i, s i • E i x - ∑ i, s i • G i x) 0 := by
      have h1 := hus.sub hvs.toIsDisplacement
      simp only [sub_self] at h1
      exact h1
    have hw := hvs.virtual_work _ _ hd
    have hmaj := (hC halfSpace).major 0
    have hexp : ∀ x, energyForm (isotropic lam mu) (∑ i, s i • E i x) (∑ i, s i • E i x) =
        energyForm (isotropic lam mu) (∑ i, s i • G i x) (∑ i, s i • G i x) +
          2 * energyForm (isotropic lam mu) (∑ i, s i • G i x)
            (∑ i, s i • E i x - ∑ i, s i • G i x) +
          energyForm (isotropic lam mu) (∑ i, s i • E i x - ∑ i, s i • G i x)
            (∑ i, s i • E i x - ∑ i, s i • G i x) := fun x => by
      generalize ∑ i, s i • E i x = e
      generalize ∑ i, s i • G i x = f
      have h1 := energyForm_sub_left (isotropic lam mu) e f (e - f)
      have h2 := energyForm_sub_left (isotropic lam mu) e f e
      have h3 := energyForm_sub_left (isotropic lam mu) e f f
      have h4 := energyForm_comm hmaj f (e - f)
      have h5 := energyForm_comm hmaj e (e - f)
      have h6 := energyForm_comm hmaj f e
      linarith
    simp only [hexp]
    have i1 := integrable_energyForm (hC halfSpace) hvs.square_integrable hvs.square_integrable
    have i2 := integrable_energyForm (hC halfSpace) hvs.square_integrable hd.square_integrable
    have i3 := integrable_energyForm (hC halfSpace) hd.square_integrable hd.square_integrable
    have i12 : Integrable (fun x => energyForm (isotropic lam mu) (∑ i, s i • G i x) (∑ i, s i • G i x) +
        2 * energyForm (isotropic lam mu) (∑ i, s i • G i x) (∑ i, s i • E i x - ∑ i, s i • G i x))
        (volume.restrict (F.cut halfSpace)) := i1.add (i2.const_mul 2)
    rw [integral_add i12 i3, integral_add i1 (i2.const_mul 2),
      integral_const_mul, hw, mul_zero, add_zero]
    exact le_add_of_nonneg_right (setIntegral_nonneg hmH fun x hx =>
      (hC halfSpace).energyForm_nonneg (x := x) hx.1 (hd.symm x))
  · -- the energy splits over the two sides of the plane
    rw [← integral_energyForm_sum (hC univ) hE s, setIntegral_congr_set hset]
    have hi : IntegrableOn (fun x => energyForm (isotropic lam mu) (∑ i, s i • E i x)
        (∑ i, s i • E i x)) (F.cut univ) := hint s
    exact setIntegral_union hdisj hoL.measurableSet
      (hi.mono_set (sdiff_subset_sdiff_left (subset_univ _))) (hi.mono_set hLU)
  · -- unique continuation
    have hus := isEquilibrium_sum (hC univ) hu s
    refine lt_of_le_of_ne (setIntegral_nonneg hoL.measurableSet fun x _ =>
      (hC univ).energyForm_nonneg (mem_univ x) (hsymm s x)) fun h0 => hs ?_
    have h1 := strain_ae_eq_zero_of_energy (hC univ) (hsymm s) hus.square_integrable
      hoL.measurableSet hLU h0.symm
    refine coefficients_eq_zero isOpen_univ hF hcut hψ hEu ?_
    refine strain_ae_eq_zero (isOpen_univ.sdiff isClosed_closure) hcut.isPreconnected hmu hlam
      (hus.locallyIntegrable.mono_set sdiff_subset) ?_ (hsymm s) (fun Φ hΦ => hus.weak_strain hΦ)
      (fun φ hφ hc ht => hus.virtual_work φ _ (isDisplacement_of_test hφ hc ht)) hoL hneL hLU h1
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (hus.square_integrable.locallyIntegrable (by norm_num))

end MegathrustSlipGauge
