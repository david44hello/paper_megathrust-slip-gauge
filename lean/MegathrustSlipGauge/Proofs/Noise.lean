-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Real Module
namespace MegathrustSlipGauge
public noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Exact square moment for the exponential tilt used in the radial tail bound. -/
private theorem gaussian_tilt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ x : ℝ, exp (t / (2 * (a + t)) * x ^ 2) ∂gaussianReal 0 1) =
      √((a + t) / a) := by
  rw [integral_gaussianReal_eq_integral_smul (by simp)]
  have hp : 0 < a + t := add_pos ha ht
  have hform (x : ℝ) :
      gaussianPDFReal 0 1 x • exp (t / (2 * (a + t)) * x ^ 2) =
        (√(2 * π))⁻¹ * exp (-(a / (2 * (a + t))) * x ^ 2) := by
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hform]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 1
  have hπ := Real.pi_pos
  field_simp

/-- Rotating to an orthonormal basis reduces the exponential moment to a product. -/
theorem gaussian_radial_moment {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ x : H, exp (t / (2 * (a + t)) * ‖x‖ ^ 2) ∂stdGaussian H) =
      √((a + t) / a) ^ finrank ℝ H := by
  let b := stdOrthonormalBasis ℝ H
  have hnorm (x : Fin (finrank ℝ H) → ℝ) :
      ‖∑ i, x i • b i‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [← b.equiv_apply_euclideanSpace (WithLp.toLp 2 x), LinearIsometryEquiv.norm_map,
      EuclideanSpace.real_norm_sq_eq]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  simp_rw [hnorm, Finset.mul_sum, Real.exp_sum,
    integral_fintype_prod_eq_pow (fun z : ℝ => exp (t / (2 * (a + t)) * z ^ 2)),
    gaussian_tilt ha ht, Fintype.card_fin]

private theorem gaussian_tilt_bound {a t : ℝ} {d : ℕ}
    (ha : 0 < a) (ha2 : a ^ 2 = (d : ℝ)) (ht : 0 < t) :
    √((a + t) / a) ^ d ≤ exp (t / (2 * (a + t)) * (a + t) ^ 2) * exp (-(t ^ 2) / 2) := by
  have hp := add_pos ha ht
  have h : √((a + t) / a) ≤ exp (t / (2 * a)) := by
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [sq, ← exp_add, show t / (2 * a) + t / (2 * a) = t / a by ring,
      add_div, div_self ha.ne', add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (sqrt_nonneg _) h d).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add, ← ha2]
  congr 1
  field_simp
  ring

/-- Radial tail in the effective dimension, obtained from Markov's inequality
applied to the exact exponential moment of the squared norm. -/
theorem gaussian_radial_tail (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hd : 0 < finrank ℝ H) (t : ℝ) (ht : 0 < t) :
    (stdGaussian H).real {x | √(finrank ℝ H : ℝ) + t ≤ ‖x‖} ≤ exp (-(t ^ 2) / 2) := by
  let a := √(finrank ℝ H : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have ha2 : a ^ 2 = (finrank ℝ H : ℝ) := Real.sq_sqrt (by positivity)
  let θ := t / (2 * (a + t))
  have hθ : 0 < θ := by unfold θ; positivity
  let f := fun x : H => exp (θ * ‖x‖ ^ 2)
  let b := exp (θ * (a + t) ^ 2)
  have hm : (∫ x, f x ∂stdGaussian H) = √((a + t) / a) ^ finrank ℝ H :=
    gaussian_radial_moment ha ht
  have hi : Integrable f (stdGaussian H) := by
    by_contra h
    rw [integral_undef h] at hm
    exact (show 0 < √((a + t) / a) ^ finrank ℝ H by positivity).ne hm
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => (exp_pos _).le)) hi b
  rw [hm] at hmark
  have hs : {x : H | a + t ≤ ‖x‖} ⊆ {x | b ≤ f x} := by
    intro x hx
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_pos ha ht).le hx 2) hθ.le)
  exact (measureReal_mono (μ := stdGaussian H) hs).trans
    (le_of_mul_le_mul_left (hmark.trans (gaussian_tilt_bound ha ha2 ht)) (exp_pos _))


open scoped InnerProductSpace

/-- Orthogonal projection of white noise is standard Gaussian on the target space. -/
theorem gaussian_projection (W : Submodule ℝ H) :
    (stdGaussian H).map W.orthogonalProjectionOnto = stdGaussian W := by
  apply Measure.ext_of_charFun
  funext t
  have he : charFun ((stdGaussian H).map W.orthogonalProjectionOnto) t =
      charFun (stdGaussian H) (t : H) := by
    rw [charFun_apply, charFun_apply,
      integral_map W.orthogonalProjectionOnto.continuous.aemeasurable (by fun_prop)]
    simp only [W.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [he, charFun_stdGaussian, charFun_stdGaussian]
  rfl


variable {ι κ ν α : Type*}
open Matrix WithLp

theorem eNorm_eq [Fintype κ] (v : κ → ℝ) : eNorm v = ‖toLp 2 v‖ := by
  have hs : ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [eNorm, ← hs, Real.sqrt_sq (norm_nonneg _)]

theorem proj_contract [Fintype κ] [Fintype ν] {P : Matrix κ κ ℝ} {W : Matrix κ ν ℝ}
    (hP : IsPerpProj P W) (v : κ → ℝ) : eNorm (P *ᵥ v) ≤ eNorm v := by
  have hp : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1, mulVec_mulVec, hP.2.1, dotProduct_comm]
  have hn : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hp, dotProduct_comm (P *ᵥ v)] at hn
  apply Real.sqrt_le_sqrt
  linarith

theorem isPerpProj_exists_proof [Fintype κ] [Fintype ν] (W : Matrix κ ν ℝ) :
    ∃ P : Matrix κ κ ℝ, IsPerpProj P W := by
  classical
  let K := LinearMap.range (Matrix.toEuclideanLin W)
  let f := (WithLp.linearEquiv 2 ℝ (κ → ℝ))
  let A := f.toLinearMap.comp (Kᗮ.starProjection.toLinearMap.comp f.symm.toLinearMap)
  let P := LinearMap.toMatrix' A
  have hp (v : κ → ℝ) : toLp 2 (P *ᵥ v) = Kᗮ.starProjection (toLp 2 v) := by
    rw [show P = LinearMap.toMatrix' A from rfl, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨P, ?_, ?_, fun v => ?_⟩
  · ext i j
    have h := Kᗮ.inner_starProjection_left_eq_right
      (toLp 2 (Pi.single i 1)) (toLp 2 (Pi.single j 1))
    simpa [← hp, EuclideanSpace.inner_eq_star_dotProduct, mulVec_single_one, single_dotProduct,
      dotProduct_single] using h
  · ext i j
    have h : toLp 2 ((P * P) *ᵥ Pi.single j 1) = toLp 2 (P *ᵥ Pi.single j 1) := by
      rw [← mulVec_mulVec, hp, hp]
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
    simpa [mulVec_single_one] using congrArg (fun z => z.ofLp i) h
  · have he : P *ᵥ v = 0 ↔ toLp 2 (P *ᵥ v) = 0 := by simp
    rw [he, hp, Submodule.starProjection_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    constructor
    · rintro ⟨z,h⟩
      exact ⟨z.ofLp, (congrArg WithLp.ofLp h).symm⟩
    · rintro ⟨θ,rfl⟩
      exact ⟨toLp 2 θ,rfl⟩

private theorem orthogonal_tail [Fintype κ] [Fintype ν] [DecidableEq κ]
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (R : Matrix κ ν ℝ)
    (f : (κ → ℝ) → ℝ) (hf : ∀ η θ, f η ≤ eNorm (η - (L⁻¹ * R) *ᵥ θ))
    (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | √(dEff R) + t ≤ f η} ≤ ENNReal.ofReal (exp (-t ^ 2 / 2)) := by
  classical
  let W := L⁻¹ * R
  let K := LinearMap.range (Matrix.toEuclideanLin W)
  let T := Kᗮ
  have hrank : (finrank ℝ T : ℝ) = dEff R := by
    have hk : finrank ℝ K = R.rank := by
      have h := W.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun κ ℝ).toBasis
        (EuclideanSpace.basisFun ν ℝ).toBasis
      rw [← show W.rank = finrank ℝ K from h]
      exact rank_mul_eq_right_of_isUnit_det _ _ (by
        rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact hL.inv)
    have he : finrank ℝ K + finrank ℝ T = Fintype.card κ := by
      simpa using K.finrank_add_finrank_orthogonal
    rw [hk] at he
    rw [dEff, eq_sub_iff_add_eq, add_comm]
    exact_mod_cast he
  let P := fun η : κ → ℝ => T.orthogonalProjectionOnto (toLp 2 η)
  have hle (η : κ → ℝ) : f η ≤ ‖P η‖ := by
    have hm : toLp 2 η - T.starProjection (toLp 2 η) ∈ K := by
      have h := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) (toLp 2 η)
      rwa [Submodule.orthogonal_orthogonal] at h
    obtain ⟨z,hz⟩ := hm
    have he : toLp 2 (W *ᵥ z.ofLp) = toLp 2 η - T.starProjection (toLp 2 η) := hz
    apply (hf η z.ofLp).trans
    rw [eNorm_eq, WithLp.toLp_sub, he, sub_sub_cancel]
    exact le_rfl
  rw [← hrank]
  apply le_trans (measure_mono (show {η | √(finrank ℝ T : ℝ) + t ≤ f η} ⊆
      P ⁻¹' {z : T | √(finrank ℝ T : ℝ) + t ≤ ‖z‖} from fun η h => le_trans h (hle η)))
  have hp : (stdGauss κ).map P = stdGaussian T := by
    rw [← gaussian_projection T, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmeas : Measurable P := T.orthogonalProjectionOnto.continuous.measurable.comp (by fun_prop)
  have hset : MeasurableSet {z : T | √(finrank ℝ T : ℝ) + t ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_id.norm
  rw [← Measure.map_apply hmeas hset, hp]
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le]
  rcases Nat.eq_zero_or_pos (finrank ℝ T) with hd | hd
  · have : Subsingleton T := Module.finrank_zero_iff.mp hd
    have he : {z : T | √(finrank ℝ T : ℝ) + t ≤ ‖z‖} = ∅ := by
      ext z
      simp [Subsingleton.elim z 0, hd, ht.not_ge]
    rw [he, measure_empty, ENNReal.toReal_zero]
    exact (exp_pos _).le
  exact gaussian_radial_tail T hd t ht


theorem thm3_3_general_proof [Fintype κ] [DecidableEq κ] [Fintype ν] (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (N : Set (κ → ℝ))
    (hN : ∀ u ∈ N, ∀ θ : ν → ℝ, u + R *ᵥ θ ∈ N) (u0 : κ → ℝ) (hu0 : u0 ∈ N) (t : ℝ)
    (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L N (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  refine orthogonal_tail L hL R (fun η => farkasDist L N (u0 + L *ᵥ η)) ?_ t ht
  intro η θ
  have hb : BddBelow ((fun u => eNorm (L⁻¹ *ᵥ (u0 + L *ᵥ η - u))) '' N) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact Real.sqrt_nonneg _
  apply (csInf_le hb (Set.mem_image_of_mem _ (hN u0 hu0 θ))).trans
  rw [add_sub_add_left_eq_sub, mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec,
    mulVec_mulVec]

theorem frame_translate [Fintype ι] [Fintype ν] [Fintype α] {μ : Type*} [Fintype μ]
    (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ) (cap : ℝ)
    (u : κ → ℝ) (hu : u ∈ anull Gaft Gdip R cap) (θ : ν → ℝ) :
    u + R *ᵥ θ ∈ anull Gaft Gdip R cap := by
  obtain ⟨x,r,θ',hx,hr,hc,rfl⟩ := hu
  exact ⟨x,r,θ' + θ,hx,hr,hc,by rw [mulVec_add, add_assoc]⟩

theorem thm3_3_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap) (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L (anull Gaft Gdip R cap) (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  exact thm3_3_general_proof L hL R _ (frame_translate Gaft Gdip R cap) u0 hu0 t ht

theorem thm5_2_event_proof [Fintype κ] [DecidableEq κ] [Fintype ν] (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (P : Matrix κ κ ℝ) (hP : IsPerpProj P (L⁻¹ * R))
    (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t < eNorm (P *ᵥ (L⁻¹ *ᵥ (L *ᵥ η)))} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  let f := fun η => eNorm (P *ᵥ (L⁻¹ *ᵥ (L *ᵥ η)))
  refine (measure_mono (show {η | √(dEff R) + t < f η} ⊆ {η | √(dEff R) + t ≤ f η}
    from fun η (h : √(dEff R) + t < f η) => h.le)).trans (orthogonal_tail L hL R f ?_ t ht)
  intro η θ
  have hz := (hP.2.2 ((L⁻¹ * R) *ᵥ θ)).mpr ⟨θ,rfl⟩
  unfold f
  rw [mulVec_mulVec η L⁻¹ L, nonsing_inv_mul _ hL, one_mulVec]
  simpa only [mulVec_sub, hz, sub_zero] using proj_contract hP (η - (L⁻¹ * R) *ᵥ θ)

end

end MegathrustSlipGauge
