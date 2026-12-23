-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model

/-!
# The viscosity proxy of one Maxwell voxel at fixed total strain

The stress relaxes as `σ(t) = σ₀ - 2 μ ε(t)`, and the viscous strain grows at the rate `σ(t) / (2 η)`.
The solution is `ε(t) = σ₀ / (2 μ) (1 - exp (-μ t / η))`.
-/

@[expose] public section

namespace MegathrustSlipGauge

open Filter Topology

/-- The viscous strain of the voxel. -/
theorem maxwell_strain {mu eta sig : ℝ} (hmu : 0 < mu) (heta : 0 < eta) {eps : ℝ → ℝ}
    (h0 : eps 0 = 0) (hode : ∀ t, HasDerivAt eps ((sig - 2 * mu * eps t) / (2 * eta)) t) (t : ℝ) :
    eps t = sig / (2 * mu) * (1 - Real.exp (-(mu * t / eta))) := by
  -- the product with the growing exponential is constant
  have hg : ∀ s, HasDerivAt (fun s => (eps s - sig / (2 * mu)) * Real.exp (mu * s / eta)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => mu * s / eta) (mu / eta) s := by
      simpa using ((hasDerivAt_id s).const_mul mu).div_const eta
    refine (((hode s).sub_const (sig / (2 * mu))).mul h1.exp).congr_deriv ?_
    field_simp
    ring
  have h2 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [h0, mul_zero, zero_div, Real.exp_zero, mul_one, zero_sub] at h2
  have h3 : eps t - sig / (2 * mu) = -(sig / (2 * mu)) * Real.exp (-(mu * t / eta)) := by
    rw [← h2, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination h3

/-- The proxy is at least the viscosity, and it tends to the viscosity for short times. -/
theorem maxwell_proxy {mu eta sig : ℝ} (hmu : 0 < mu) (heta : 0 < eta) (hsig : 0 < sig)
    {eps : ℝ → ℝ} (h0 : eps 0 = 0)
    (hode : ∀ t, HasDerivAt eps ((sig - 2 * mu * eps t) / (2 * eta)) t) :
    (∀ dt, 0 < dt → 0 < eps dt ∧ eta ≤ sig * dt / (2 * eps dt)) ∧
      Tendsto (fun dt => sig * dt / (2 * eps dt)) (𝓝[>] 0) (𝓝 eta) := by
  constructor
  · intro dt hdt
    have hx : 0 < mu * dt / eta := by positivity
    have h1 : Real.exp (-(mu * dt / eta)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hx)
    have h2 := Real.add_one_le_exp (-(mu * dt / eta))
    have hs := maxwell_strain hmu heta h0 hode dt
    have hpos : 0 < eps dt := by
      rw [hs]
      exact mul_pos (by positivity) (by linarith)
    refine ⟨hpos, ?_⟩
    rw [le_div_iff₀ (by positivity), hs]
    calc eta * (2 * (sig / (2 * mu) * (1 - Real.exp (-(mu * dt / eta)))))
        = eta * sig / mu * (1 - Real.exp (-(mu * dt / eta))) := by field_simp
      _ ≤ eta * sig / mu * (mu * dt / eta) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = sig * dt := by field_simp
  · have h1 := (hode 0).tendsto_slope_zero_right
    simp only [zero_add, h0, sub_zero, mul_zero, smul_eq_mul] at h1
    have h2 : Tendsto (fun dt => sig / 2 / (dt⁻¹ * eps dt)) (𝓝[>] 0)
        (𝓝 (sig / 2 / (sig / (2 * eta)))) :=
      tendsto_const_nhds.div h1 (by positivity)
    have h3 : sig / 2 / (sig / (2 * eta)) = eta := by field_simp
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    have hdt' : dt ≠ 0 := ne_of_gt hdt
    by_cases he : eps dt = 0
    · simp [he]
    · field_simp

end MegathrustSlipGauge
