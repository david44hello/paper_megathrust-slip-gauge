-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

open scoped MatrixOrder
open WithLp

theorem mech_geometry [Fintype ι] (V : ℝ) (S : Matrix ι ι ℝ) :
    Convex ℝ (kmech V S) ∧ IsCompact (kmech V S) := by
  have he : kmech V S = Set.Icc 0 (fun _ => V) ∩ S.mulVecLin ⁻¹' Set.Ici 0 := by
    ext s
    exact and_congr_left' forall_and
  rw [he]
  exact ⟨(convex_Icc _ _).inter ((convex_Ici _).linear_preimage S.mulVecLin),
    isCompact_Icc.inter_right (isClosed_Ici.preimage S.mulVecLin.continuous_of_finiteDimensional)⟩

theorem whitening [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (hs : Sig.PosDef) :
    ∃ W : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ,
      (∀ v, ‖W v‖ ^ 2 = v ⬝ᵥ (Sig⁻¹ *ᵥ v)) ∧ (∀ v, mahal Sig v = ‖W v‖) ∧
      (∀ z, ∃ w, (∀ v, ⟪z, W v⟫ = w ⬝ᵥ v) ∧ ‖z‖ = Real.sqrt (w ⬝ᵥ (Sig *ᵥ w))) := by
  let B := CFC.sqrt Sig⁻¹
  have hb : Bᵀ = B := by simpa using (CFC.sqrt_nonneg Sig⁻¹).posSemidef.isHermitian.eq
  have hbb : B * B = Sig⁻¹ := CFC.sqrt_mul_sqrt_self _ hs.inv.posSemidef.nonneg
  have hu : IsUnit B.det := by
    have h := (isUnit_iff_isUnit_det _).mp hs.inv.isUnit
    rw [← hbb, det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have he : B * Sig * B = 1 := by
    have heq : Sig = (B * B)⁻¹ := by rw [hbb, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs.isUnit)]
    rw [heq, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
      nonsing_inv_mul _ hu]
  let W := (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap.comp B.mulVecLin
  have hi (z : EuclideanSpace ℝ κ) (v : κ → ℝ) : ⟪z, W v⟫ = (B *ᵥ z.ofLp) ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change z.ofLp ⬝ᵥ (B *ᵥ v) = _
    rw [dotProduct_mulVec, ← mulVec_transpose, hb]
  have hn (v : κ → ℝ) : ‖W v‖ ^ 2 = v ⬝ᵥ (Sig⁻¹ *ᵥ v) := by
    rw [← real_inner_self_eq_norm_sq, hi]
    change (B *ᵥ (B *ᵥ v)) ⬝ᵥ v = _
    rw [mulVec_mulVec, hbb, dotProduct_comm]
  refine ⟨W, hn, fun v => ?_, fun z => ⟨B *ᵥ z.ofLp, hi z, ?_⟩⟩
  · rw [mahal, ← hn, Real.sqrt_sq (norm_nonneg _)]
  · have h := hi z (Sig *ᵥ (B *ᵥ z.ofLp))
    have hz : W (Sig *ᵥ (B *ᵥ z.ofLp)) = z := by
      change toLp 2 (B *ᵥ (Sig *ᵥ (B *ᵥ z.ofLp))) = z
      rw [mulVec_mulVec, mulVec_mulVec, he, one_mulVec]
    rw [← h, hz, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem thm2_1_convex_compact_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (rho : ℝ) :
    Convex ℝ (feasRho Vpl S Sig G uobs rho) ∧ IsCompact (feasRho Vpl S Sig G uobs rho) := by
  obtain ⟨W, _, hm, _⟩ := whitening Sig hSig
  let P := W.comp G.mulVecLin
  have he : feasRho Vpl S Sig G uobs rho =
      kmech Vpl S ∩ P ⁻¹' Metric.closedBall (-W uobs) rho := by
    ext s
    simp [feasRho, P, hm, Metric.mem_closedBall, dist_eq_norm, add_comm]
  rw [he]
  obtain ⟨hk, hc⟩ := mech_geometry Vpl S
  exact ⟨hk.inter ((convex_closedBall _ _).linear_preimage P),
    hc.inter_right (Metric.isClosed_closedBall.preimage P.continuous_of_finiteDimensional)⟩

theorem thm2_1_attained_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (c : ι → ℝ) (hne : (feasRho Vpl S Sig G uobs rho).Nonempty) :
    ∃ smin ∈ feasRho Vpl S Sig G uobs rho, ∃ smax ∈ feasRho Vpl S Sig G uobs rho,
      ∀ s ∈ feasRho Vpl S Sig G uobs rho, c ⬝ᵥ smin ≤ c ⬝ᵥ s ∧ c ⬝ᵥ s ≤ c ⬝ᵥ smax := by
  have hc := (thm2_1_convex_compact_proof Vpl S Sig hSig G uobs rho).2
  have hd : Continuous (fun x => c ⬝ᵥ x) := by unfold dotProduct; fun_prop
  obtain ⟨a, ha, hm⟩ := hc.exists_isMinOn hne hd.continuousOn
  obtain ⟨b, hb, hM⟩ := hc.exists_isMaxOn hne hd.continuousOn
  exact ⟨a, ha, b, hb, fun _ hx => ⟨hm hx, hM hx⟩⟩

/-- A squared-distance minimizer on a convex set satisfies the sharp Pythagorean
inequality, including boundary minimizers. -/
private theorem pythagorean_profile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : Set H} (hy : Convex ℝ Y)
    (u : H) {p : H} (hp : p ∈ Y)
    (hm : ∀ w ∈ Y, ‖u - p‖ ^ 2 ≤ ‖u - w‖ ^ 2) {z : H} (hz : z ∈ Y) :
    ‖u - p‖ ^ 2 + ‖z - p‖ ^ 2 ≤ ‖u - z‖ ^ 2 := by
  have : Nonempty Y := ⟨⟨p, hp⟩⟩
  have hmin : ‖u - p‖ = ⨅ w : Y, ‖u - (w : H)‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => le_of_sq_le_sq (hm w w.2) (norm_nonneg _)
    · exact ciInf_le (f := fun w : Y => ‖u - (w : H)‖)
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨p, hp⟩
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hy hp).mp hmin z hz
  have he := norm_sub_sq_real (u - p) (z - p)
  rw [sub_sub_sub_cancel_right] at he
  linarith


theorem thm4_minimizer_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (hV : 0 ≤ Vpl)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) :
    ∃ sstar ∈ kmech Vpl S, IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar := by
  have hz : (0 : ι → ℝ) ∈ kmech Vpl S := by simp [kmech, hV]
  obtain ⟨W, hn, _⟩ := whitening Sig hSig
  apply (mech_geometry Vpl S).2.exists_isMinOn ⟨0, hz⟩
  have h : Continuous (fun x => ‖W (uobs + G.mulVecLin x)‖ ^ 2) :=
    (W.continuous_of_finiteDimensional.comp
      (continuous_const.add G.mulVecLin.continuous_of_finiteDimensional)).norm.pow 2
  unfold chi2
  simpa only [Function.comp_def, mulVecLin_apply, hn] using h.continuousOn
    (s := kmech Vpl S)

theorem thm4_expansion_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ)
    (sstar : ι → ℝ) (hs : sstar ∈ kmech Vpl S) (hmin : IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar) :
    ∀ s ∈ kmech Vpl S, chi2 Sig G uobs sstar + mahal Sig (G *ᵥ (s - sstar)) ^ 2 ≤ chi2 Sig G uobs s := by
  intro s h
  obtain ⟨W, hn, hm, _⟩ := whitening Sig hSig
  let P := W.comp G.mulVecLin
  have he (x : ι → ℝ) : ‖-W uobs - P x‖ ^ 2 = chi2 Sig G uobs x := by
    rw [← neg_add', norm_neg]
    change ‖W uobs + W (G *ᵥ x)‖ ^ 2 = _
    rw [← map_add, hn]
    rfl
  have hl : ∀ z ∈ P '' kmech Vpl S, ‖-W uobs - P sstar‖ ^ 2 ≤ ‖-W uobs - z‖ ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [he, he]
    exact hmin hx
  have hp := pythagorean_profile ((mech_geometry Vpl S).1.linear_image P) (-W uobs)
    ⟨sstar, hs, rfl⟩ hl (z := P s) ⟨s, h, rfl⟩
  rw [he, he, ← map_sub] at hp
  rw [hm]
  exact hp

theorem thm4_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (sstar : ι → ℝ)
    (hs : sstar ∈ kmech Vpl S) (hmin : IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar) (dchi : ℝ)
    (hd : 0 < dchi) :
    {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} =
        feasRho Vpl S Sig G uobs (Real.sqrt (chi2 Sig G uobs sstar + dchi)) ∧
      IsCompact {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} ∧
      Convex ℝ {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} ∧
      ∀ s, s ∈ kmech Vpl S → chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi →
        mahal Sig (G *ᵥ (s - sstar)) ≤ Real.sqrt dchi := by
  have hp : 0 ≤ chi2 Sig G uobs sstar := by
    simpa [chi2] using hSig.inv.posSemidef.dotProduct_mulVec_nonneg (uobs + G *ᵥ sstar)
  have he : {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} =
      feasRho Vpl S Sig G uobs (Real.sqrt (chi2 Sig G uobs sstar + dchi)) := by
    ext s
    exact and_congr_right fun _ => (Real.sqrt_le_sqrt_iff (add_nonneg hp hd.le)).symm
  obtain ⟨hv,hc⟩ := thm2_1_convex_compact_proof Vpl S Sig hSig G uobs
    (Real.sqrt (chi2 Sig G uobs sstar + dchi))
  refine ⟨he, he.symm ▸ hc, he.symm ▸ hv, fun s h hb => ?_⟩
  apply (Real.le_sqrt (show 0 ≤ mahal Sig (G *ᵥ (s - sstar)) from Real.sqrt_nonneg _) hd.le).mpr
  exact le_of_add_le_add_left ((thm4_expansion_proof Vpl S Sig hSig G uobs sstar hs hmin s h).trans hb)

end MegathrustSlipGauge
