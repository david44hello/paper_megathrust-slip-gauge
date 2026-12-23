-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

public import MegathrustSlipGauge.Proofs.Attainment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

/-- Normalize the whitened residual. At distance zero the resulting dual vector is zero. -/
private theorem residual_direction [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (u y : κ → ℝ)
    (N : Set (κ → ℝ)) (hopt : ∀ v ∈ N,
      (L⁻¹ *ᵥ (u - y)) ⬝ᵥ (L⁻¹ *ᵥ (v - y)) ≤ 0) :
    ∃ w, eNorm (Lᵀ *ᵥ w) ≤ 1 ∧ (∀ v ∈ N, w ⬝ᵥ v ≤ w ⬝ᵥ y) ∧
      w ⬝ᵥ u - w ⬝ᵥ y = eNorm (L⁻¹ *ᵥ (u - y)) := by
  let r := L⁻¹ *ᵥ (u - y)
  let d := eNorm r
  let z := d⁻¹ • r
  let w := (L⁻¹)ᵀ *ᵥ z
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : r ⬝ᵥ r = d ^ 2 :=
    (Real.sq_sqrt (show 0 ≤ r ⬝ᵥ r from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).symm
  have hw (x : κ → ℝ) : w ⬝ᵥ x = d⁻¹ * (r ⬝ᵥ (L⁻¹ *ᵥ x)) := by
    unfold w
    rw [mulVec_transpose, ← dotProduct_mulVec]
    exact smul_dotProduct _ _ _
  have hz : Lᵀ *ᵥ w = z := by
    unfold w
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ hL, transpose_one, one_mulVec]
  refine ⟨w, ?_, fun v hv => ?_, ?_⟩
  · rw [hz]
    have he : z ⬝ᵥ z ≤ 1 := by
      unfold z
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hd2]
      by_cases h : d = 0
      · simp [h]
      rw [sq, inv_mul_cancel_left₀ h, inv_mul_cancel₀ h]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by rwa [one_pow]⟩
  · rw [← sub_nonpos, ← dotProduct_sub, hw]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd) (hopt v hv)
  · rw [← dotProduct_sub, hw]
    change d⁻¹ * (r ⬝ᵥ r) = d
    rw [hd2, sq]
    by_cases h : d = 0
    · simp [h]
    exact inv_mul_cancel_left₀ h d

/-- Each patch spends its relocking budget on a maximizing geometry, or spends
nothing when all the scores are negative. This realizes the shared-cap penalty. -/
private theorem allocate_budget [Fintype ι] {μ : Type*} [Fintype μ]
    (D : μ → ι → ℝ) (cap : ℝ) (hc : 0 ≤ cap) :
    ∃ (marg : ι → ℝ) (r : μ → ι → ℝ), 0 ≤ marg ∧ (∀ m, 0 ≤ D m + marg) ∧
      (∀ m, 0 ≤ r m) ∧ (∀ i, ∑ m, r m i ≤ cap) ∧
      -(∑ m, D m ⬝ᵥ r m) = cap * ∑ i, marg i := by
  classical
  let score := fun i (m : Option μ) => m.elim 0 (fun j => -D j i)
  have hex (i) : ∃ k, ∀ m, score i m ≤ score i k := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (score i) Finset.univ_nonempty
    exact ⟨k,fun m => hk m (mem_univ _)⟩
  choose k hk using hex
  let marg := fun i => score i (k i)
  let r := fun (m : μ) (i : ι) => if k i = some m then cap else 0
  refine ⟨marg,r,fun i => hk i none,fun m i => ?_,fun m i => ?_,fun i => ?_,?_⟩
  · exact neg_le_iff_add_nonneg'.mp (show -D m i ≤ marg i from hk i (some m))
  · change 0 ≤ r m i
    unfold r
    split <;> simp [hc]
  · cases he : k i <;> simp [r,he,hc]
  · simp only [dotProduct]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases he : k i <;> simp [r,he,marg,score,mul_comm]

private theorem null_polar [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    {μ : Type*} [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ)
    (R : Matrix κ ν ℝ) (cap : ℝ) (w y : κ → ℝ) (hy : y ∈ anull Gaft Gdip R cap)
    (hsup : ∀ v ∈ anull Gaft Gdip R cap, w ⬝ᵥ v ≤ w ⬝ᵥ y) :
    Rᵀ *ᵥ w = 0 ∧ ∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0 := by
  classical
  constructor
  · have h (θ : ν → ℝ) : (Rᵀ *ᵥ w) ⬝ᵥ θ ≤ 0 := by
      have h := hsup _ (frame_translate _ _ _ _ _ hy θ)
      rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose] at h
      linarith
    ext i
    have h1 := h (Pi.single i 1)
    have h2 := h (Pi.single i (-1))
    rw [dotProduct_single, mul_one] at h1
    rw [dotProduct_single, mul_neg_one] at h2
    exact le_antisymm h1 (neg_nonpos.mp h2)
  · intro m j
    let d : μ → α → ℝ := Pi.single m (Pi.single j (1 : ℝ))
    have hd (i : μ) : 0 ≤ d i := by
      intro k
      by_cases h : i = m <;> by_cases h' : k = j <;> simp [d,h,h']
    have hm : y + (Gaft m *ᵥ Pi.single j 1) ∈ anull Gaft Gdip R cap := by
      obtain ⟨x,r,θ,hx,hr,hc,rfl⟩ := hy
      refine ⟨x+d,r,θ,fun i => add_nonneg (hx i) (hd i),hr,hc,?_⟩
      have he : (∑ i, Gaft i *ᵥ d i) = Gaft m *ᵥ Pi.single j 1 := by
        rw [Finset.sum_eq_single m]
        · simp [d]
        · intro i _ h; simp [d,h]
        · simp
      simp only [Pi.add_apply, mulVec_add, Finset.sum_add_distrib, he]
      abel
    have h := hsup _ hm
    rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single_one] at h
    change ((Gaft m)ᵀ *ᵥ w) j ≤ 0
    linarith

theorem thm3_2_strong_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α]
    {μ : Type*} [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ)
    (R : Matrix κ ν ℝ) (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap)
    (uobs : κ → ℝ) :
    ∃ (w : κ → ℝ) (mu : ι → ℝ), eNorm (Lᵀ *ᵥ w) ≤ 1 ∧ Rᵀ *ᵥ w = 0 ∧ 0 ≤ mu ∧
      (∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) ∧ (∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) ∧
      w ⬝ᵥ uobs - cap * ∑ i, mu i = farkasDist L (anull Gaft Gdip R cap) uobs := by
  obtain ⟨hc,hv⟩ := thm3_anull_closed_convex_proof Gaft Gdip R cap
  obtain ⟨y,hy,he,hopt⟩ := closest_model _ hc hv ⟨0,null_zero _ _ _ hcap⟩ L hL uobs
  obtain ⟨w,hw,hsup,hd⟩ := residual_direction L hL uobs y _ hopt
  obtain ⟨hr,ha⟩ := null_polar Gaft Gdip R cap w y hy hsup
  obtain ⟨mu,r,hmu,hb,hn,hs,hval⟩ :=
    allocate_budget (fun m => (Gdip m)ᵀ *ᵥ w) cap hcap
  refine ⟨w,mu,hw,hr,hmu,ha,hb,?_⟩
  have hup := null_support Gaft Gdip R cap w mu hr hmu ha hb y hy
  have hm : -(∑ m, Gdip m *ᵥ r m) ∈ anull Gaft Gdip R cap :=
    ⟨0,r,0,fun _ => le_rfl,hn,hs,by simp⟩
  have hlo := hsup _ hm
  simp only [dotProduct_neg, dotProduct_sum, dotProduct_mulVec, ← mulVec_transpose] at hlo
  rw [he, ← hd, le_antisymm hup (hval ▸ hlo)]

end MegathrustSlipGauge
