-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Analysis.CarlemanLocal

/-!
# Unique continuation for elliptic inequalities of second order

If `|∑ a_{ij} ∂_i ∂_j w| ≤ C (|w| + |Dw|)` on a connected open set, with smooth elliptic
coefficients, and `w` vanishes on a nonempty open subset, then `w` vanishes everywhere. The map `w`
has values in `ℝ^k`. The proof is the classical one with a Carleman estimate, see
`Carl.carleman_estimate`.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set

namespace MegathrustSlipGauge

/-- **Unique continuation.** Let `Ω ⊆ ℝ^m` be open and connected, let `a_{ij}` be smooth, symmetric
and positive definite on `Ω`, and let `w : Ω → ℝ^k` be smooth with
`|∑ a_{ij} ∂_i ∂_j w| ≤ C (|w| + |Dw|)`. If `w` vanishes on a nonempty open subset of `Ω`, then it
vanishes on `Ω`. -/
theorem unique_continuation {m k : ℕ} {Ω : Set (Eu m)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    {a : Eu m → Fin m → Fin m → ℝ} (ha : ContDiffOn ℝ ∞ a Ω)
    (hsymm : ∀ y ∈ Ω, ∀ i j, a y i j = a y j i)
    (hpos : ∀ y ∈ Ω, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a y i j * ξ i * ξ j)
    {w : Eu m → Eu k} (hw : ContDiffOn ℝ ∞ w Ω) {C : ℝ}
    (hineq : ∀ y ∈ Ω, ‖∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ w) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ≤
        C * (‖w y‖ + ‖fderiv ℝ w y‖))
    {O : Set (Eu m)} (hO : IsOpen O) (hne : O.Nonempty) (hOΩ : O ⊆ Ω) (h0 : ∀ y ∈ O, w y = 0) :
    ∀ y ∈ Ω, w y = 0 := by
  set Z : Set (Eu m) := interior {y | y ∈ Ω ∧ w y = 0} with hZ
  have hZo : IsOpen Z := isOpen_interior
  have hZs' : Z ⊆ {y | y ∈ Ω ∧ w y = 0} := interior_subset
  have hZs : ∀ y ∈ Z, y ∈ Ω ∧ w y = 0 := fun y hy => hZs' hy
  have hOZ : O ⊆ Z := interior_maximal (fun y hy => ⟨hOΩ hy, h0 y hy⟩) hO
  have hne' : (Ω ∩ Z).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hOΩ hy, hOZ hy⟩
  suffices h1 : Ω ⊆ Z from fun y hy => (hZs y (h1 hy)).2
  refine hc.subset_of_closure_inter_subset hZo hne' ?_
  rintro x ⟨hxZ, hxΩ⟩
  by_contra hx
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  obtain ⟨p, hpZ, hxp⟩ := Metric.mem_closure_iff.1 hxZ (ρ / 2) (by positivity)
  -- the point `x₀` outside of `Z` which is closest to `p`
  obtain ⟨x₀, hx₀, hd⟩ := hZo.isClosed_compl.exists_infDist_eq_dist ⟨x, hx⟩ p
  have h2 : dist p x₀ ≤ dist p x := hd ▸ Metric.infDist_le_dist_of_mem hx
  have h3 : ∀ y, dist p y < dist p x₀ → y ∈ Z := by
    intro y hy
    by_contra hyZ
    have h4 := Metric.infDist_le_dist_of_mem (x := p) (s := Zᶜ) hyZ
    linarith
  have hx₀Ω : x₀ ∈ Ω := hρΩ (by
    rw [Metric.mem_ball]
    calc dist x₀ x ≤ dist x₀ p + dist p x := dist_triangle _ _ _
      _ < ρ := by
        rw [dist_comm x₀ p]
        rw [dist_comm x p] at hxp
        linarith)
  have h5 := Carl.vanish_near_sphere hΩ ha hsymm hpos hw hineq hx₀Ω (p := p)
    (fun h => hx₀ (h ▸ hpZ)) fun y _ hy => (hZs y (h3 y (by
      rwa [dist_comm p y, dist_comm p x₀, dist_eq_norm, dist_eq_norm]))).2
  refine hx₀ (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [h5, hΩ.mem_nhds hx₀Ω] with y hy1 hy2 using ⟨hy2, hy1⟩

end MegathrustSlipGauge
