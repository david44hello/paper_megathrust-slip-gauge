-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.WeakHarmonic

/-!
# Unique continuation for the strain of an equilibrium displacement
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set
open scoped ContDiff

/-! ### Pairings of locally integrable functions with test functions -/

namespace NavierContinuation

/-- A locally integrable function times a test function is integrable. -/
theorem integrableOn_mul_test {U : Set Space} (hU : IsOpen U) {f χ : Space → ℝ}
    (hf : LocallyIntegrableOn f U) (hχ : IsTestFunction U χ) :
    IntegrableOn (fun x => f x * χ x) U := by
  have h1 : IntegrableOn f (tsupport χ) :=
    hf.integrableOn_compact_subset hχ.support hχ.compact
  have h2 : IntegrableOn (fun x => f x * χ x) (tsupport χ) :=
    h1.mul_continuousOn hχ.smooth.continuous.continuousOn hχ.compact
  refine h2.of_forall_sdiff_eq_zero hU.measurableSet fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]

/-- The components of a locally integrable vector field are locally integrable. -/
theorem locallyIntegrableOn_vector {U : Set Space} {u : Space → Space}
    (hu : LocallyIntegrableOn u U) (i : Fin 3) : LocallyIntegrableOn (fun x => u x i) U := by
  intro x hx
  obtain ⟨t, ht, h⟩ := hu x hx
  exact ⟨t, ht, (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp h⟩

/-- The components of a locally integrable tensor field are locally integrable. -/
theorem locallyIntegrableOn_tensor {U : Set Space} {E : Space → Tensor}
    (hE : LocallyIntegrableOn E U) (i j : Fin 3) : LocallyIntegrableOn (fun x => E x i j) U := by
  intro x hx
  obtain ⟨t, ht, h⟩ := hE x hx
  exact ⟨t, ht, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)).integrable_comp h⟩

/-- A constant multiple of a test function is a test function. -/
theorem isTestFunction_const_mul {U : Set Space} {χ : Space → ℝ} (h : IsTestFunction U χ) (c : ℝ) :
    IsTestFunction U fun x => c * χ x where
  smooth := contDiff_const.mul h.smooth
  compact := h.compact.mul_left
  support := (tsupport_mul_subset_right (f := fun _ => c) (g := χ)).trans h.support

/-- The partial derivative of a constant multiple. -/
theorem pd_const_mul {χ : Space → ℝ} (h : ContDiff ℝ ∞ χ) (c : ℝ) (j : Fin 3) (x : Space) :
    pd j (fun y => c * χ y) x = c * pd j χ x := by
  unfold pd
  rw [fderiv_const_mul (h.differentiable (by simp)).differentiableAt]
  rfl

/-- The pairing with the Laplace operator is the sum of the pairings with the second derivatives. -/
theorem integral_mul_lap {U : Set Space} (hU : IsOpen U) {f χ : Space → ℝ}
    (hf : LocallyIntegrableOn f U) (hχ : IsTestFunction U χ) :
    ∫ x in U, f x * lap χ x = ∑ l, ∫ x in U, f x * pd l (pd l χ) x := by
  rw [← integral_finsetSum _ fun l _ => integrableOn_mul_test hU hf ((hχ.pd l).pd l)]
  simp only [lap, Finset.mul_sum]

/-- The integral of a finite double sum with constant weights. -/
theorem integral_weighted_sum {U : Set Space} (c : Tensor) {g : Fin 3 → Fin 3 → Space → ℝ}
    (hg : ∀ i j, IntegrableOn (g i j) U) :
    ∫ x in U, ∑ i, ∑ j, c i j * g i j x = ∑ i, ∑ j, c i j * ∫ x in U, g i j x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hg i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hg i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The strain identity for the test tensor `c χ` with a constant symmetric tensor `c`. -/
theorem strain_const {U : Set Space} (hU : IsOpen U) {u : Space → Space} {E : Space → Tensor}
    (hu : LocallyIntegrableOn u U) (hE : LocallyIntegrableOn E U)
    (hstrain : ∀ Φ : Space → Tensor, IsTestTensor U Φ →
      (∫ x in U, ddot (E x) (Φ x)) + ∫ x in U, dotDiv (u x) Φ x = 0)
    {χ : Space → ℝ} (hχ : IsTestFunction U χ) (c : Tensor) (hc : ∀ i j, c i j = c j i) :
    (∑ i, ∑ j, c i j * ∫ x in U, E x i j * χ x) +
      ∑ i, ∑ j, c i j * ∫ x in U, u x i * pd j χ x = 0 := by
  have hΦ : IsTestTensor U fun x i j => c i j * χ x :=
    isTestTensor_of_components (fun i j => isTestFunction_const_mul hχ (c i j))
      fun x i j => by rw [hc i j]
  rw [← hstrain _ hΦ, ← integral_weighted_sum c fun i j =>
      integrableOn_mul_test hU (locallyIntegrableOn_tensor hE i j) hχ,
    ← integral_weighted_sum c fun i j =>
      integrableOn_mul_test hU (locallyIntegrableOn_vector hu i) (hχ.pd j)]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dotDiv_eq hΦ.smooth, pd_const_mul hχ.smooth]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The weak strain by components**: `2 ∫ E_pq χ = -∫ u_p ∂_q χ - ∫ u_q ∂_p χ`. -/
theorem strain_component {U : Set Space} (hU : IsOpen U) {u : Space → Space} {E : Space → Tensor}
    (hu : LocallyIntegrableOn u U) (hE : LocallyIntegrableOn E U)
    (hsymm : ∀ x i j, E x i j = E x j i)
    (hstrain : ∀ Φ : Space → Tensor, IsTestTensor U Φ →
      (∫ x in U, ddot (E x) (Φ x)) + ∫ x in U, dotDiv (u x) Φ x = 0)
    {χ : Space → ℝ} (hχ : IsTestFunction U χ) (p q : Fin 3) :
    2 * ∫ x in U, E x p q * χ x =
      -(∫ x in U, u x p * pd q χ x) - ∫ x in U, u x q * pd p χ x := by
  have h := strain_const hU hu hE hstrain hχ
    (fun i j => (if i = p then 1 else 0) * (if j = q then 1 else 0) +
      (if i = q then 1 else 0) * (if j = p then 1 else 0)) fun i j => by ring
  have h2 : ∫ x in U, E x q p * χ x = ∫ x in U, E x p q * χ x := by simp_rw [hsymm _ q p]
  have h3 : ∀ (r s : Fin 3) (X : Tensor),
      ∑ i, ∑ j, (if i = r then 1 else 0) * (if j = s then 1 else 0) * X i j = X r s := by
    intro r s X
    fin_cases r <;> fin_cases s <;> simp
  simp only [add_mul, Finset.sum_add_distrib, h3, h2] at h
  linarith

/-- The work density of the vector field `χ e_i` in an isotropic body. -/
theorem energyForm_symGrad {χ : Space → ℝ} (h : ContDiff ℝ ∞ χ) (lam mu : ℝ) {e : Tensor}
    (he : ∀ i j, e i j = e j i) (i : Fin 3) (x : Space) :
    energyForm (isotropic lam mu) e (symGrad (fun y => χ y • EuclideanSpace.single i (1 : ℝ)) x) =
      lam * ∑ k, e k k * pd i χ x + 2 * mu * ∑ l, e i l * pd l χ x := by
  have hp : ∀ j k : Fin 3, pd j (fun y => (χ y • EuclideanSpace.single i (1 : ℝ) : Space) k) x =
      if k = i then pd j χ x else 0 := by
    intro j k
    have h1 : (fun y => (χ y • EuclideanSpace.single i (1 : ℝ) : Space) k) =
        fun y => (if k = i then 1 else 0) * χ y := by
      funext y
      simp [mul_comm]
    rw [h1, pd_const_mul h]
    simp
  have h10 := he 1 0
  have h20 := he 2 0
  have h21 := he 2 1
  simp only [energyForm, isotropic, symGrad, hp, Fin.sum_univ_three]
  fin_cases i <;> simp [h10, h20, h21] <;> ring

/-- **The equilibrium equations by components**:
`lam ∑_k ∫ E_kk ∂_i χ + 2 mu ∑_l ∫ E_il ∂_l χ = 0`. -/
theorem work_component {U : Set Space} (hU : IsOpen U) {lam mu : ℝ} {E : Space → Tensor}
    (hE : LocallyIntegrableOn E U) (hsymm : ∀ x i j, E x i j = E x j i)
    (hwork : ∀ φ : Space → Space, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, energyForm (isotropic lam mu) (E x) (symGrad φ x) = 0)
    {χ : Space → ℝ} (hχ : IsTestFunction U χ) (i : Fin 3) :
    lam * ∑ k, (∫ x in U, E x k k * pd i χ x) +
      2 * mu * ∑ l, ∫ x in U, E x i l * pd l χ x = 0 := by
  have h := hwork (fun y => χ y • EuclideanSpace.single i (1 : ℝ))
    (hχ.smooth.smul contDiff_const) hχ.compact.smul_right
    ((tsupport_smul_subset_left χ _).trans hχ.support)
  simp_rw [energyForm_symGrad hχ.smooth lam mu (hsymm _) i] at h
  have h1 : ∀ k l m : Fin 3, IntegrableOn (fun x => E x k l * pd m χ x) U := fun k l m =>
    integrableOn_mul_test hU (locallyIntegrableOn_tensor hE k l) (hχ.pd m)
  rw [integral_add ((integrable_finsetSum _ fun k _ => h1 k k i).const_mul _)
    ((integrable_finsetSum _ fun l _ => h1 i l l).const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun k _ => h1 k k i,
    integral_finsetSum _ fun l _ => h1 i l l] at h
  exact h

end NavierContinuation

open NavierContinuation in
/-- **Unique continuation for the Navier equations** with constant isotropic moduli. Let `E` be the
weak strain of `u` on the connected open set `U`, let the virtual work vanish for all smooth vector
fields with compact support in `U`, and let `E` vanish on a nonempty open subset. Then `E` vanishes
almost everywhere on `U`. -/
theorem strain_ae_eq_zero {U O : Set Space} (hU : IsOpen U) (hc : IsPreconnected U) {lam mu : ℝ}
    (hmu : 0 < mu) (hlam : 0 < 3 * lam + 2 * mu) {u : Space → Space} {E : Space → Tensor}
    (hu : LocallyIntegrableOn u U) (hE : LocallyIntegrableOn E U) (hsymm : ∀ x i j, E x i j = E x j i)
    (hstrain : ∀ Φ : Space → Tensor, IsTestTensor U Φ →
      (∫ x in U, ddot (E x) (Φ x)) + ∫ x in U, dotDiv (u x) Φ x = 0)
    (hwork : ∀ φ : Space → Space, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, energyForm (isotropic lam mu) (E x) (symGrad φ x) = 0)
    (hO : IsOpen O) (hne : O.Nonempty) (hOU : O ⊆ U) (h0 : ∀ᵐ x ∂volume.restrict O, E x = 0) :
    ∀ᵐ x ∂volume.restrict U, E x = 0 := by
  -- the pairings of the components of the strain and of the displacement with a function
  set a : Fin 3 → Fin 3 → (Space → ℝ) → ℝ := fun p q χ => ∫ x in U, E x p q * χ x with ha
  set b : Fin 3 → (Space → ℝ) → ℝ := fun p χ => ∫ x in U, u x p * χ x with hb
  have hA : ∀ χ, IsTestFunction U χ → ∀ p q, 2 * a p q χ = -b p (pd q χ) - b q (pd p χ) :=
    fun χ hχ p q => strain_component hU hu hE hsymm hstrain hχ p q
  have hW : ∀ χ, IsTestFunction U χ → ∀ i,
      lam * ∑ k, a k k (pd i χ) + 2 * mu * ∑ l, a i l (pd l χ) = 0 :=
    fun χ hχ i => work_component hU hE hsymm hwork hχ i
  have hEc := locallyIntegrableOn_tensor hE
  -- the trace is weakly harmonic
  have htr : ∀ χ, IsTestFunction U χ → ∑ k, ∑ l, a k k (pd l (pd l χ)) = 0 := by
    intro χ hχ
    have h1 : ∀ i, _ := fun i => hW _ (hχ.pd i) i
    have h2 : ∀ k l, _ := fun k l => hA _ ((hχ.pd l).pd l) k k
    have h4 : ∀ k l, pd l (pd l (pd k χ)) = pd k (pd l (pd l χ)) := fun k l => by
      rw [pd_comm hχ.smooth l k, pd_comm (hχ.pd l).smooth l k]
    have h5 : ∀ k l, pd k (pd l (pd k χ)) = pd l (pd k (pd k χ)) := fun k l =>
      pd_comm (hχ.pd k).smooth k l
    have h3 : ∀ k l, 2 * a k l (pd l (pd k χ)) =
        -b k (pd k (pd l (pd l χ))) - b l (pd l (pd k (pd k χ))) := by
      intro k l
      have h := hA _ ((hχ.pd k).pd l) k l
      rwa [h4 k l, h5 k l] at h
    have h6 : ∑ k, ∑ l, a k l (pd l (pd k χ)) = ∑ k, ∑ l, a k k (pd l (pd l χ)) := by
      have h7 : 2 * ∑ k, ∑ l, a k l (pd l (pd k χ)) = 2 * ∑ k, ∑ l, a k k (pd l (pd l χ)) := by
        simp only [Finset.mul_sum, h2, h3, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun k l => b l (pd l (pd k (pd k χ))))]
      linarith
    have h8 : lam * ∑ k, ∑ l, a k k (pd l (pd l χ)) + 2 * mu * ∑ k, ∑ l, a k l (pd l (pd k χ)) =
        0 := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => h1 i
    rw [h6, ← add_mul] at h8
    exact (mul_eq_zero.1 h8).resolve_left (by linarith)
  have htrace : ∀ᵐ x ∂volume.restrict U, ∑ k, E x k k = 0 := by
    have hloc : LocallyIntegrableOn (fun x => ∑ k, E x k k) U := by
      intro x hx
      obtain ⟨t, ht, h⟩ := hE x hx
      refine ⟨t, ht, integrable_finsetSum _ fun k _ => ?_⟩
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) k)).integrable_comp h
    refine IsWeaklyHarmonic.ae_eq_zero hU hc ⟨hloc, fun χ hχ => ?_⟩ hO hne hOU ?_
    · rw [integral_mul_lap hU hloc hχ, ← htr χ hχ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ha, ← integral_finsetSum _ fun k _ => integrableOn_mul_test hU (hEc k k) ((hχ.pd l).pd l)]
      simp only [Finset.sum_mul]
    · filter_upwards [h0] with x hx
      simp [hx]
  have htr0 : ∀ χ, IsTestFunction U χ → ∑ k, a k k χ = 0 := by
    intro χ hχ
    rw [ha, ← integral_finsetSum _ fun k _ => integrableOn_mul_test hU (hEc k k) hχ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [htrace] with x hx
    rw [← Finset.sum_mul, hx, zero_mul, Pi.zero_apply]
  -- the components of the displacement are weakly harmonic
  have hu0 : ∀ χ, IsTestFunction U χ → ∀ i, ∑ l, b i (pd l (pd l χ)) = 0 := by
    intro χ hχ i
    have h1 := hW χ hχ i
    rw [htr0 _ (hχ.pd i), mul_zero, zero_add] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (by linarith)
    have h3 := htr0 _ (hχ.pd i)
    have h4 : 2 * ∑ l, a i l (pd l χ) = -∑ l, b i (pd l (pd l χ)) + ∑ l, a l l (pd i χ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h5 := hA _ (hχ.pd l) i l
      have h6 := hA _ (hχ.pd i) l l
      rw [pd_comm hχ.smooth i l] at h5
      linarith
    rw [h2, h3] at h4
    linarith
  -- the components of the strain are weakly harmonic
  have hcomp : ∀ i j, ∀ᵐ x ∂volume.restrict U, E x i j = 0 := by
    intro i j
    refine IsWeaklyHarmonic.ae_eq_zero hU hc ⟨hEc i j, fun χ hχ => ?_⟩ hO hne hOU ?_
    · rw [integral_mul_lap hU (hEc i j) hχ]
      have h1 : ∀ k l, pd k (pd l (pd l χ)) = pd l (pd l (pd k χ)) := fun k l => by
        rw [pd_comm (hχ.pd l).smooth k l, pd_comm hχ.smooth k l]
      have h2 : 2 * ∑ l, a i j (pd l (pd l χ)) =
          -∑ l, b i (pd l (pd l (pd j χ))) - ∑ l, b j (pd l (pd l (pd i χ))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hA _ ((hχ.pd l).pd l) i j, h1, h1]
      rw [hu0 _ (hχ.pd j) i, hu0 _ (hχ.pd i) j] at h2
      linarith
    · filter_upwards [h0] with x hx
      simp [hx]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hcomp i)] with x hx
  funext i j
  exact hx i j

end MegathrustSlipGauge
