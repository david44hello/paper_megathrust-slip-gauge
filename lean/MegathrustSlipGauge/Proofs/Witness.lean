-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

public import MegathrustSlipGauge.Proofs.Profile
public import MegathrustSlipGauge.Proofs.Noise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

theorem covariance_cauchy [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (hs : Sig.PosDef)
    (w v : κ → ℝ) :
    |w ⬝ᵥ v| ≤ Real.sqrt (w ⬝ᵥ (Sig *ᵥ w)) * mahal Sig v := by
  obtain ⟨W,hq,hm,_⟩ := whitening Sig hs
  have hinv : Sig⁻¹ *ᵥ (Sig *ᵥ w) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs.isUnit), one_mulVec]
  have hsym : Sigᵀ = Sig := by simpa using hs.isHermitian.eq
  have hx : (Sig *ᵥ w) ⬝ᵥ (Sig⁻¹ *ᵥ v) = w ⬝ᵥ v := by
    rw [← vecMul_transpose, hsym, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs.isUnit), one_mulVec]
  have he : ‖W (Sig *ᵥ w)‖ = Real.sqrt (w ⬝ᵥ (Sig *ᵥ w)) := by
    rw [← hm, mahal, hinv, dotProduct_comm]
  have h := norm_add_sq_real (W (Sig *ᵥ w)) (W v)
  rw [← map_add, hq, hq, hq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hinv, hx, dotProduct_comm v w] at h
  have hij : ⟪W (Sig *ᵥ w), W v⟫ = w ⬝ᵥ v := by linarith
  rw [← hij, ← he, hm]
  exact abs_real_inner_le_norm _ _

theorem thm2_2_weak_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (c : ι → ℝ) (w : κ → ℝ) (al be ga : ι → ℝ) (hw : IsDualWitness S G c w al be ga) :
    ∀ s ∈ feasRho Vpl S Sig G uobs rho, dualBound Vpl Sig uobs rho w be ≤ c ⬝ᵥ s := by
  intro s h
  obtain ⟨⟨hx,ht⟩, hn⟩ := h
  obtain ⟨ha,hb,hg,rfl⟩ := hw
  have hobs := (covariance_cauchy Sig hSig w (uobs + G *ᵥ s)).trans
    (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
  rw [dotProduct_add] at hobs
  have hbox : -(Vpl * ∑ i, be i) ≤ al ⬝ᵥ s - be ⬝ᵥ s := by
    rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (ha i) (hx i).1,
      mul_le_mul_of_nonneg_left (hx i).2 (hb i)]
  have hstress : 0 ≤ ga ⬝ᵥ (S *ᵥ s) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hg i) (ht i)
  rw [dualBound, sub_dotProduct, add_dotProduct, add_dotProduct, mulVec_transpose,
    mulVec_transpose, ← dotProduct_mulVec, ← dotProduct_mulVec]
  linarith only [hbox, hstress, (abs_le.mp hobs).1]

theorem thm2_2_excludes_zero_proof [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (rho : ℝ) (a : ι → ℝ) (w : κ → ℝ) (al be ga : ι → ℝ)
    (hw : IsDualWitness S G (Sᵀ *ᵥ a) w al be ga) (hpos : 0 < dualBound Vpl Sig uobs rho w be) :
    ∀ s ∈ feasRho Vpl S Sig G uobs rho, 0 < a ⬝ᵥ (S *ᵥ s) := by
  intro s hs
  have h := thm2_2_weak_proof Vpl S Sig hSig G uobs rho _ w al be ga hw s hs
  rw [mulVec_transpose, ← dotProduct_mulVec] at h
  exact hpos.trans_le h

theorem null_zero [Fintype ι] [Fintype ν] [Fintype α] {μ : Type*} [Fintype μ]
    (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    {cap : ℝ} (hcap : 0 ≤ cap) : 0 ∈ anull Gaft Gdip R cap :=
  ⟨0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, by simp [hcap], by simp⟩

theorem null_support [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (cap : ℝ) (w : κ → ℝ) (mu : ι → ℝ) (hR : Rᵀ *ᵥ w = 0) (hmu : 0 ≤ mu)
    (haft : ∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) (hdip : ∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) :
    ∀ y ∈ anull Gaft Gdip R cap, w ⬝ᵥ y ≤ cap * ∑ i, mu i := by
  rintro _ ⟨x,r,θ,hx,hr,hc,rfl⟩
  have ha : (∑ m, w ⬝ᵥ (Gaft m *ᵥ x m)) ≤ 0 := by
    refine Finset.sum_nonpos fun m _ => ?_
    rw [dotProduct_mulVec, ← mulVec_transpose]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (haft m j) (hx m j)
  have hb : -(∑ m, w ⬝ᵥ (Gdip m *ᵥ r m)) ≤ cap * ∑ i, mu i := by
    simp_rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc i) (hmu i))
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← neg_mul, mul_comm (r m i)]
    exact mul_le_mul_of_nonneg_right (neg_le_iff_add_nonneg'.mpr (hdip m i)) (hr m i)
  rw [dotProduct_add, dotProduct_sub, dotProduct_sum, dotProduct_sum, dotProduct_mulVec,
    ← mulVec_transpose, hR, zero_dotProduct]
  linarith

theorem dot_eNorm_le [Fintype κ] (x y : κ → ℝ) : x ⬝ᵥ y ≤ eNorm x * eNorm y := by
  rw [eNorm_eq, eNorm_eq]
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem thm3_2_weak_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ)
    (w : κ → ℝ) (mu : ι → ℝ) (hw : eNorm (Lᵀ *ᵥ w) ≤ 1) (hR : Rᵀ *ᵥ w = 0) (hmu : 0 ≤ mu)
    (haft : ∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) (hdip : ∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) :
    w ⬝ᵥ uobs - cap * ∑ i, mu i ≤ farkasDist L (anull Gaft Gdip R cap) uobs := by
  apply le_csInf ((Set.nonempty_of_mem (null_zero Gaft Gdip R hcap)).image _)
  rintro _ ⟨y,hy,rfl⟩
  have hs := null_support Gaft Gdip R cap w mu hR hmu haft hdip y hy
  have hn := (dot_eNorm_le (Lᵀ *ᵥ w) (L⁻¹ *ᵥ (uobs - y))).trans
    (mul_le_mul_of_nonneg_right hw (show 0 ≤ eNorm _ from Real.sqrt_nonneg _))
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hL,
    one_mulVec, dotProduct_sub, one_mul] at hn
  linarith only [hn, hs]

end MegathrustSlipGauge
