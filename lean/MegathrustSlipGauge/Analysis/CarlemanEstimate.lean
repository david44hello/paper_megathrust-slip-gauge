-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Analysis.CarlemanCalculus

/-!
# The Carleman estimate

For a smooth elliptic operator `L u = ∑ ∂_i (a_{ij} ∂_j u)` and a smooth function `ψ` without
critical points on a compact set `K`, the weight `φ = exp (λ ψ)` satisfies
`c ∫ e^{2τφ} (τ |∇u|² + τ³ u²) ≤ ∫ e^{2τφ} |L u|²` for all large `τ` and all smooth `u` with support
in `K`.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set

namespace MegathrustSlipGauge

namespace Carl

variable {m : ℕ} {a : Fin m → Fin m → Eu m → ℝ} {K : Set (Eu m)}

/-! ### Bounds on compact sets -/

/-- A quadratic form with continuous coefficients is bounded on a compact set. -/
theorem exists_form_bound (hK : IsCompact K) {h : Fin m → Fin m → Eu m → ℝ}
    (hh : ∀ i j, Continuous (h i j)) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ ξ : Fin m → ℝ,
      |∑ i, ∑ j, h i j y * ξ i * ξ j| ≤ C * ∑ i, ξ i ^ 2 := by
  choose B hB using fun i j => hK.exists_bound_of_continuousOn (hh i j).continuousOn
  refine ⟨∑ i, ∑ j, |B i j|, by positivity, fun y hy ξ => ?_⟩
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : |h i j y| ≤ |B i j| := (hB i j y hy).trans (le_abs_self _)
  have h2 : ∀ k, ξ k ^ 2 ≤ ∑ i, ξ i ^ 2 := fun k =>
    Finset.single_le_sum (f := fun i => ξ i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have h3 : |ξ i * ξ j| ≤ ∑ i, ξ i ^ 2 := by
    have h4 := h2 i
    have h5 := h2 j
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ξ i + ξ j), sq_nonneg (ξ i - ξ j)]
  rw [mul_assoc, abs_mul]
  exact mul_le_mul h1 h3 (abs_nonneg _) (abs_nonneg _)

/-- A pointwise positive definite form with continuous coefficients is uniformly elliptic on a
compact set. -/
theorem exists_elliptic_const (hK : IsCompact K) (ha : ∀ i j, Continuous (a i j))
    (hpos : ∀ y ∈ K, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j y * ξ i * ξ j) :
    ∃ α, 0 < α ∧ ∀ y ∈ K, ∀ ξ : Fin m → ℝ,
      α * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j y * ξ i * ξ j := by
  have h1 : IsCompact (K ×ˢ Metric.sphere (0 : Eu m) 1) := hK.prod (isCompact_sphere _ _)
  have h2 : Continuous fun p : Eu m × Eu m => ∑ i, ∑ j, a i j p.1 * p.2 i * p.2 j := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have h3 := (ha i j).comp (continuous_fst (X := Eu m) (Y := Eu m))
    have h4 : ∀ k : Fin m, Continuous fun p : Eu m × Eu m => p.2 k := fun k => by fun_prop
    exact (h3.mul (h4 i)).mul (h4 j)
  obtain ⟨α, hα, h3⟩ := h1.exists_forall_le' h2.continuousOn (a := 0) (by
    rintro ⟨y, ξ⟩ ⟨hy, hξ⟩
    refine hpos y hy (fun i => ξ i) fun h0 => ?_
    have h4 : ξ = 0 := by
      ext i
      exact congrFun h0 i
    rw [h4] at hξ
    simp at hξ)
  refine ⟨α, hα, fun y hy ξ => ?_⟩
  by_cases h0 : ξ = 0
  · simp [h0]
  set x : Eu m := WithLp.toLp 2 ξ with hx
  have hx0 : x ≠ 0 := fun h => h0 (by
    funext i
    exact congrArg (fun z : Eu m => z i) h)
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hn2 : ‖x‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hx]
  have h4 := h3 (y, ‖x‖⁻¹ • x) ⟨hy, by simp [norm_smul, hn.ne']⟩
  have h5 : ∑ i, ∑ j, a i j y * (‖x‖⁻¹ • x) i * (‖x‖⁻¹ • x) j =
      (‖x‖ ^ 2)⁻¹ * ∑ i, ∑ j, a i j y * ξ i * ξ j := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hx, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [h5] at h4
  rw [← hn2]
  rw [le_inv_mul_iff₀ (by positivity)] at h4
  linarith

/-- A continuous function that is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_le (hK : IsCompact K) {f : Eu m → ℝ} (hf : Continuous f)
    (h : ∀ y ∈ K, 0 < f y) : ∃ c, 0 < c ∧ ∀ y ∈ K, c ≤ f y :=
  hK.exists_forall_le' hf.continuousOn h

/-- A continuous function is bounded on a compact set. -/
theorem exists_abs_le (hK : IsCompact K) {f : Eu m → ℝ} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, |f y| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|, abs_nonneg _, fun y hy => (hC y hy).trans (le_abs_self _)⟩

/-! ### The weight `exp (λ ψ)` -/

/-- The weight function `φ = exp (λ ψ)`. -/
noncomputable def wt (l : ℝ) (ψ : Eu m → ℝ) : Eu m → ℝ := fun y => Real.exp (l * ψ y)

theorem contDiff_wt (l : ℝ) {ψ : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (wt l ψ) :=
  (contDiff_const.mul hψ).exp

theorem wt_pos (l : ℝ) (ψ : Eu m → ℝ) (y : Eu m) : 0 < wt l ψ y := Real.exp_pos _

/-- The partial derivatives of the weight. -/
theorem pd_wt (l : ℝ) {ψ : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin m) :
    pd i (wt l ψ) = fun y => wt l ψ y * (l * pd i ψ y) := by
  unfold wt
  rw [pd_exp (contDiff_const.mul hψ), pd_const_mul _ hψ]

/-- The vector field `a ∇φ` for the weight `φ = exp (λ ψ)`. -/
theorem flow_wt (l : ℝ) {ψ : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin m) :
    flow a (wt l ψ) i = fun y => l * (wt l ψ y * flow a ψ i y) := by
  funext y
  simp only [flow, pd_wt l hψ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The form `A(∇φ, ∇φ)` for the weight `φ = exp (λ ψ)`. -/
theorem en_wt (l : ℝ) {ψ : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    en a (wt l ψ) (wt l ψ) = fun y => l ^ 2 * ((wt l ψ y * wt l ψ y) * en a ψ ψ y) := by
  funext y
  simp only [en, flow_wt l hψ, pd_wt l hψ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The derivatives of the vector field `a ∇φ` for the weight. -/
theorem pd_flow_wt (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (l : ℝ) {ψ : Eu m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (i k : Fin m) (y : Eu m) : pd i (flow a (wt l ψ) k) y =
      l ^ 2 * wt l ψ y * (pd i ψ y * flow a ψ k y) + l * wt l ψ y * pd i (flow a ψ k) y := by
  have h1 := contDiff_wt l hψ
  have h2 := contDiff_flow ha hψ k
  rw [flow_wt l hψ, pd_const_mul _ (h1.mul h2), pd_mul h1 h2, pd_wt l hψ]
  ring

/-- The derivatives of the form `A(∇φ, ∇φ)` for the weight. -/
theorem pd_en_wt (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (l : ℝ) {ψ : Eu m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin m) (y : Eu m) : pd i (en a (wt l ψ) (wt l ψ)) y =
      l ^ 2 * wt l ψ y ^ 2 * (2 * l * en a ψ ψ y * pd i ψ y + pd i (en a ψ ψ) y) := by
  have h1 := contDiff_wt l hψ
  have h2 := contDiff_en ha hψ hψ
  rw [en_wt l hψ, pd_const_mul _ ((h1.mul h1).mul h2), pd_mul (h1.mul h1) h2, pd_mul h1 h1,
    pd_wt l hψ]
  ring

/-- The quadratic form `H_f(∇v)` of the commutator. -/
noncomputable def hess (a : Fin m → Fin m → Eu m → ℝ) (f v : Eu m → ℝ) (y : Eu m) : ℝ :=
  2 * ∑ i, ∑ l, flow a v i y * pd i (flow a f l) y * pd l v y -
    ∑ l, flow a f l y * ∑ i, ∑ j, pd l (a i j) y * pd j v y * pd i v y

/-- The commutator form of the weight `exp (λ ψ)`. -/
theorem hess_wt (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i) (l : ℝ)
    {ψ v : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : Eu m) : hess a (wt l ψ) v y =
      2 * l ^ 2 * wt l ψ y * en a ψ v y ^ 2 + l * wt l ψ y * hess a ψ v y := by
  have h1 : ∑ i, ∑ k, flow a v i y * pd i (flow a (wt l ψ) k) y * pd k v y =
      l ^ 2 * wt l ψ y * (en a v ψ y * en a ψ v y) +
        l * wt l ψ y * ∑ i, ∑ k, flow a v i y * pd i (flow a ψ k) y * pd k v y := by
    have e1 : en a v ψ y * en a ψ v y =
        ∑ i, ∑ k, (flow a v i y * pd i ψ y) * (flow a ψ k y * pd k v y) :=
      Finset.sum_mul_sum _ _ _ _
    simp only [e1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pd_flow_wt ha l hψ]
    ring
  have h2 : ∑ k, flow a (wt l ψ) k y * ∑ i, ∑ j, pd k (a i j) y * pd j v y * pd i v y =
      l * wt l ψ y * ∑ k, flow a ψ k y * ∑ i, ∑ j, pd k (a i j) y * pd j v y * pd i v y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [flow_wt l hψ]
    ring
  rw [hess, h1, h2, en_comm hs v ψ, hess]
  ring

/-- The commutator form is bounded below on compact sets. -/
theorem exists_hess_bound (hK : IsCompact K) (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {ψ : Eu m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ v : Eu m → ℝ,
      -(C * ∑ i, pd i v y ^ 2) ≤ hess a ψ v y := by
  obtain ⟨C, hC, h1⟩ := exists_form_bound hK
    (h := fun j l y => 2 * ∑ i, a i j y * pd i (flow a ψ l) y -
      ∑ k, flow a ψ k y * pd k (a l j) y) (fun j l => by
      have e1 : ContDiff ℝ ∞ fun y => 2 * ∑ i, a i j y * pd i (flow a ψ l) y -
          ∑ k, flow a ψ k y * pd k (a l j) y :=
        (contDiff_const.mul (contDiff_sum fun i => (ha i j).mul
          (contDiff_pd (contDiff_flow ha hψ l)))).sub
          (contDiff_sum fun k => (contDiff_flow ha hψ k).mul (contDiff_pd (ha l j)))
      exact e1.continuous)
  refine ⟨C, hC, fun y hy v => ?_⟩
  have h2 := (abs_le.1 (h1 y hy fun i => pd i v y)).1
  refine h2.trans (le_of_eq ?_)
  have h3 : ∑ j, ∑ l, (∑ i, a i j y * pd i (flow a ψ l) y) * pd j v y * pd l v y =
      ∑ i, ∑ l, flow a v i y * pd i (flow a ψ l) y * pd l v y := by
    simp only [flow, Finset.sum_mul]
    have e1 : ∀ i l, ∑ j, a i j y * pd j v y * pd i (flow a ψ l) y * pd l v y =
        ∑ j, a i j y * pd i (flow a ψ l) y * pd j v y * pd l v y := fun i l =>
      Finset.sum_congr rfl fun j _ => by ring
    change ∑ j, ∑ l, ∑ i, a i j y * pd i (flow a ψ l) y * pd j v y * pd l v y =
      ∑ i, ∑ l, ∑ j, a i j y * pd j v y * pd i (flow a ψ l) y * pd l v y
    simp only [e1]
    calc _ = ∑ l, ∑ j, ∑ i, a i j y * pd i (flow a ψ l) y * pd j v y * pd l v y :=
          Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, a i j y * pd i (flow a ψ l) y * pd j v y * pd l v y :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h4 : ∑ j, ∑ l, (∑ k, flow a ψ k y * pd k (a l j) y) * pd j v y * pd l v y =
      ∑ l, flow a ψ l y * ∑ i, ∑ j, pd l (a i j) y * pd j v y * pd i v y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ l, ∑ j, ∑ k, flow a ψ k y * pd k (a l j) y * pd j v y * pd l v y :=
          Finset.sum_comm
      _ = ∑ l, ∑ k, ∑ j, flow a ψ k y * pd k (a l j) y * pd j v y * pd l v y :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ j, flow a ψ k y * pd k (a l j) y * pd j v y * pd l v y :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun j _ => by ring
  rw [hess, ← h3, ← h4, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### The pointwise inequality -/

/-- The last step of the pointwise estimate, for real numbers: the two brackets absorb the rest. -/
theorem absorb_real {S T z v H B N G c C₂ C₃ τ : ℝ} (hC₂ : 0 ≤ C₂)
    (h1 : c * G ≤ H) (h2 : c ≤ N) (h3 : -(c * G + C₂ * v ^ 2) ≤ 2 * (v * B)) (h4 : z ^ 2 ≤ C₃)
    (hτ : 1 ≤ τ) (hτ' : C₂ + C₃ ≤ c * τ) : c * (τ * G + τ ^ 3 * v ^ 2) ≤
      (S - τ * T) ^ 2 + 2 * τ * (S * (T + z * v) + H + v * B + τ ^ 2 * N * (v * v)) := by
  have hτ0 : 0 ≤ τ := by linarith
  have e1 : 0 ≤ (S + τ * (z * v)) ^ 2 + (τ * T) ^ 2 := by positivity
  have e2 : 0 ≤ 2 * τ * (H - c * G) := by
    have := sub_nonneg.2 h1
    positivity
  have e3 : 0 ≤ 2 * τ * (τ ^ 2 * ((N - c) * v ^ 2)) := by
    have := sub_nonneg.2 h2
    positivity
  have e4 : 0 ≤ τ * (2 * (v * B) + (c * G + C₂ * v ^ 2)) := mul_nonneg hτ0 (by linarith)
  have e5 : 0 ≤ τ ^ 2 * ((C₃ - z ^ 2) * v ^ 2) := by
    have := sub_nonneg.2 h4
    positivity
  have e6 : 0 ≤ τ ^ 2 * ((c * τ - (C₂ + C₃)) * v ^ 2) := by
    have := sub_nonneg.2 hτ'
    positivity
  have e7 : 0 ≤ τ * ((τ - 1) * (C₂ * v ^ 2)) := by
    have := sub_nonneg.2 hτ
    positivity
  nlinarith [e1, e2, e3, e4, e5, e6, e7]

/-- A weighted Cauchy inequality for finite sums. -/
theorem neg_le_two_mul_sum {c v M : ℝ} (hc : 0 < c) (b ξ : Fin m → ℝ) (hM : ∑ i, b i ^ 2 ≤ M) :
    -(c * ∑ i, ξ i ^ 2 + M / c * v ^ 2) ≤ 2 * (v * ∑ i, b i * ξ i) := by
  have h1 : 0 ≤ ∑ i, (c * ξ i + v * b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : ∑ i, (c * ξ i + v * b i) ^ 2 =
      c ^ 2 * ∑ i, ξ i ^ 2 + 2 * c * v * ∑ i, b i * ξ i + v ^ 2 * ∑ i, b i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : v ^ 2 * ∑ i, b i ^ 2 ≤ v ^ 2 * M := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have h4 : 0 ≤ c * (c * ∑ i, ξ i ^ 2 + 2 * (v * ∑ i, b i * ξ i) + M / c * v ^ 2) := by
    have h5 : c * (c * ∑ i, ξ i ^ 2 + 2 * (v * ∑ i, b i * ξ i) + M / c * v ^ 2) =
        c ^ 2 * ∑ i, ξ i ^ 2 + 2 * c * v * ∑ i, b i * ξ i + v ^ 2 * M := by
      field_simp
    rw [h5]
    linarith
  have h6 := nonneg_of_mul_nonneg_right h4 hc
  linarith

/-- **The pointwise Carleman inequality.** Let `a_{ij}` be smooth, symmetric, and positive definite
on the compact set `K`, and let `ψ` be a smooth function without critical points on `K`. For a
suitable `λ > 0`, the weight `φ = exp (λ ψ)` and all large `τ` the square of the conjugated
operator, plus the divergence of a vector field, is at least `c (τ |∇v|² + τ³ v²)` on `K`, for every
smooth function `v`. -/
theorem exists_pointwise (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i)
    (hK : IsCompact K)
    (hpos : ∀ y ∈ K, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j y * ξ i * ξ j)
    {ψ : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ y ∈ K, ∃ i, pd i ψ y ≠ 0) :
    ∃ l, 0 < l ∧ ∃ ζ : Eu m → ℝ, ContDiff ℝ ∞ ζ ∧ ∃ c, 0 < c ∧ ∃ τ₀, 1 ≤ τ₀ ∧ ∀ τ, τ₀ ≤ τ →
      ∀ v : Eu m → ℝ, ContDiff ℝ ∞ v → ∀ y ∈ K,
        c * (τ * ∑ i, pd i v y ^ 2 + τ ^ 3 * v y ^ 2) ≤
          ((ell a v y + τ ^ 2 * en a (wt l ψ) (wt l ψ) y * v y) -
            τ * (2 * ∑ k, flow a (wt l ψ) k y * pd k v y + ell a (wt l ψ) y * v y)) ^ 2 +
          2 * τ * ∑ i, pd i (field a (flow a (wt l ψ)) (en a (wt l ψ) (wt l ψ)) (ell a (wt l ψ)) ζ
            v (τ ^ 2) i) y := by
  have hen : ∀ (v : Eu m → ℝ) (y : Eu m),
      en a v v y = ∑ i, ∑ j, a i j y * pd i v y * pd j v y := by
    intro v y
    simp only [en, flow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨α, hα, h1⟩ := exists_elliptic_const hK (fun i j => (ha i j).continuous) hpos
  obtain ⟨C₁, hC₁, h2⟩ := exists_hess_bound hK ha hψ
  obtain ⟨c₀, hc₀, h3⟩ := exists_pos_le hK (contDiff_en ha hψ hψ).continuous (fun y hy => by
    rw [hen]
    refine hpos y hy (fun i => pd i ψ y) fun h0 => ?_
    obtain ⟨i, hi⟩ := hψ0 y hy
    exact hi (congrFun h0 i))
  obtain ⟨C₄, hC₄, h4⟩ := exists_abs_le hK (f := fun y => ∑ k, flow a ψ k y * pd k (en a ψ ψ) y)
    (contDiff_sum fun k => (contDiff_flow ha hψ k).mul
      (contDiff_pd (contDiff_en ha hψ hψ))).continuous
  set κ := (C₁ + 1) / α with hκ
  have hκ0 : 0 < κ := by positivity
  set l := 1 + (κ + (C₄ + 1) / c₀) / (2 * c₀) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : κ + (C₄ + 1) / c₀ ≤ 2 * l * c₀ := by
    have e1 : 2 * l * c₀ = 2 * c₀ + (κ + (C₄ + 1) / c₀) := by
      rw [hl]
      field_simp
    rw [e1]
    linarith
  set φ := wt l ψ with hφ
  have hφs : ContDiff ℝ ∞ φ := contDiff_wt l hψ
  set ζ : Eu m → ℝ := fun y => κ * l * φ y with hζ
  have hζs : ContDiff ℝ ∞ ζ := contDiff_const.mul hφs
  have hQ := contDiff_en ha hφs hφs
  have hR := contDiff_ell ha hφs
  obtain ⟨φ₀, hφ₀, h5⟩ := exists_pos_le hK hφs.continuous fun y _ => wt_pos l ψ y
  set c := min (l * φ₀) (l ^ 3 * φ₀ ^ 3) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM, h6⟩ := exists_abs_le hK
    (f := fun y => ∑ j, (∑ i, a i j y * (pd i (ell a φ) y + pd i ζ y)) ^ 2)
    (contDiff_sum fun j => (contDiff_sum fun i => (ha i j).mul
      ((contDiff_pd hR).add (contDiff_pd hζs))).pow 2).continuous
  obtain ⟨C₃, hC₃, h7⟩ := exists_abs_le hK (f := fun y => ζ y ^ 2) (hζs.pow 2).continuous
  refine ⟨l, hl0, ζ, hζs, c, hc0, max 1 ((M / c + C₃) / c), le_max_left _ _, ?_⟩
  intro τ hτ v hv y hy
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : M / c + C₃ ≤ c * τ := by
    have := (le_max_right _ _).trans hτ
    rwa [div_le_iff₀' hc0] at this
  rw [sum_pd_field ha hs (fun i => contDiff_flow ha hφs i) hQ hR (fun y => rfl) hζs hv]
  have hφy : φ₀ ≤ φ y := h5 y hy
  have hφp : 0 < φ y := wt_pos l ψ y
  have hG : 0 ≤ ∑ i, pd i v y ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the first bracket
  have b1 : c * ∑ i, pd i v y ^ 2 ≤ hess a φ v y + ζ y * en a v v y := by
    have e1 : c ≤ l * φ y := (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hφy hl0.le)
    have e2 : ∑ i, pd i v y ^ 2 ≤ hess a ψ v y + κ * en a v v y := by
      have e3 := h2 y hy v
      have e4 : κ * (α * ∑ i, pd i v y ^ 2) ≤ κ * en a v v y := by
        rw [hen]
        exact mul_le_mul_of_nonneg_left (h1 y hy fun i => pd i v y) hκ0.le
      have e5 : κ * (α * ∑ i, pd i v y ^ 2) = (C₁ + 1) * ∑ i, pd i v y ^ 2 := by
        rw [hκ]
        field_simp
      linarith
    have e6 : hess a φ v y + ζ y * en a v v y = 2 * l ^ 2 * φ y * en a ψ v y ^ 2 +
        l * φ y * (hess a ψ v y + κ * en a v v y) := by
      rw [hφ, hess_wt ha hs l hψ, hζ]
      ring
    rw [e6]
    have e7 : 0 ≤ 2 * l ^ 2 * φ y * en a ψ v y ^ 2 := by positivity
    have e8 : c * ∑ i, pd i v y ^ 2 ≤ l * φ y * ∑ i, pd i v y ^ 2 :=
      mul_le_mul_of_nonneg_right e1 hG
    have e9 : l * φ y * ∑ i, pd i v y ^ 2 ≤ l * φ y * (hess a ψ v y + κ * en a v v y) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    linarith
  -- the second bracket
  have b2 : c ≤ ∑ k, flow a φ k y * pd k (en a φ φ) y - ζ y * en a φ φ y := by
    have e1 : ∑ k, flow a φ k y * pd k (en a φ φ) y = l ^ 3 * φ y ^ 3 *
        (2 * l * en a ψ ψ y * en a ψ ψ y + ∑ k, flow a ψ k y * pd k (en a ψ ψ) y) := by
      have e2 : en a ψ ψ y * en a ψ ψ y = ∑ k, en a ψ ψ y * (flow a ψ k y * pd k ψ y) := by
        rw [← Finset.mul_sum]
        rfl
      rw [mul_assoc (2 * l), e2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hφ, pd_en_wt ha l hψ, flow_wt l hψ]
      ring
    have e3 : ζ y * en a φ φ y = l ^ 3 * φ y ^ 3 * (κ * en a ψ ψ y) := by
      rw [hφ, en_wt l hψ, hζ]
      ring
    rw [e1, e3, ← mul_sub]
    have e4 := h3 y hy
    have e5 := (abs_le.1 (h4 y hy)).1
    have e6 : C₄ + 1 ≤ en a ψ ψ y * (2 * l * en a ψ ψ y - κ) := by
      have e7 : (C₄ + 1) / c₀ ≤ 2 * l * en a ψ ψ y - κ := by
        have : 2 * l * c₀ ≤ 2 * l * en a ψ ψ y := mul_le_mul_of_nonneg_left e4 (by positivity)
        linarith
      calc C₄ + 1 = c₀ * ((C₄ + 1) / c₀) := by field_simp
        _ ≤ en a ψ ψ y * (2 * l * en a ψ ψ y - κ) :=
          mul_le_mul e4 e7 (by positivity) (hc₀.le.trans e4)
    have e8 : 1 ≤ 2 * l * en a ψ ψ y * en a ψ ψ y + ∑ k, flow a ψ k y * pd k (en a ψ ψ) y -
        κ * en a ψ ψ y := by nlinarith
    have e9 : c ≤ l ^ 3 * φ y ^ 3 := (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ₀.le hφy 3) (by positivity))
    exact e9.trans (le_mul_of_one_le_right (by positivity) e8)
  -- the mixed term
  have b3 : -(c * ∑ i, pd i v y ^ 2 + M / c * v y ^ 2) ≤
      2 * (v y * ∑ i, flow a v i y * (pd i (ell a φ) y + pd i ζ y)) := by
    have e1 : ∑ i, flow a v i y * (pd i (ell a φ) y + pd i ζ y) =
        ∑ j, (∑ i, a i j y * (pd i (ell a φ) y + pd i ζ y)) * pd j v y := by
      simp only [flow, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    exact neg_le_two_mul_sum hc0 _ _ ((le_abs_self _).trans (h6 y hy))
  have b4 : ζ y ^ 2 ≤ C₃ := (le_abs_self _).trans (h7 y hy)
  have := absorb_real (S := ell a v y + τ ^ 2 * en a φ φ y * v y)
    (T := 2 * ∑ k, flow a φ k y * pd k v y + ell a φ y * v y) (by positivity) b1 b2 b3 b4
    hτ1 hτ2
  refine this.trans (le_of_eq ?_)
  rw [hess]
  ring

/-! ### The integrated estimate -/

theorem pd_eq_zero_of_tsupport {u : Eu m → ℝ} {y : Eu m} (hy : y ∉ tsupport u) (i : Fin m) :
    pd i u y = 0 :=
  pd_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hy)

/-- The function `L u` vanishes outside of the support of `u`. -/
theorem ell_eq_zero_of_tsupport {u : Eu m → ℝ} {y : Eu m} (hy : y ∉ tsupport u) :
    ell a u y = 0 := by
  refine Finset.sum_eq_zero fun i _ => pd_eq_zero ?_
  filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hy] with z hz
  exact Finset.sum_eq_zero fun j _ => by rw [pd_eq_zero_of_tsupport hz, mul_zero]

/-- **The Carleman estimate.** Let `a_{ij}` be smooth, symmetric, and positive definite on the
compact set `K`, and let `ψ` be a smooth function without critical points on `K`. For a suitable
`λ > 0` and `φ = exp (λ ψ)` we have `c ∫ e^{2τφ} (τ |∇u|² + τ³ u²) ≤ ∫ e^{2τφ} |L u|²` for all large
`τ` and all smooth `u` with support in `K`. -/
theorem carleman_estimate (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i)
    (hK : IsCompact K)
    (hpos : ∀ y ∈ K, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j y * ξ i * ξ j)
    {ψ : Eu m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ y ∈ K, ∃ i, pd i ψ y ≠ 0) :
    ∃ l, 0 < l ∧ ∃ c, 0 < c ∧ ∃ τ₀, 1 ≤ τ₀ ∧ ∀ τ, τ₀ ≤ τ →
      ∀ u : Eu m → ℝ, ContDiff ℝ ∞ u → tsupport u ⊆ K →
        ∫ y, c * (Real.exp (τ * wt l ψ y) ^ 2 * (τ * ∑ i, pd i u y ^ 2 + τ ^ 3 * u y ^ 2)) ≤
          ∫ y, (Real.exp (τ * wt l ψ y) * ell a u y) ^ 2 := by
  obtain ⟨l, hl, ζ, hζ, c, hc, τ₀, hτ₀, h1⟩ := exists_pointwise ha hs hK hpos hψ hψ0
  have hφs : ContDiff ℝ ∞ (wt l ψ) := contDiff_wt l hψ
  obtain ⟨M, hM, h2⟩ := exists_abs_le hK (f := fun y => ∑ i, pd i (wt l ψ) y ^ 2)
    (contDiff_sum fun i => (contDiff_pd hφs).pow 2).continuous
  refine ⟨l, hl, c / (2 * M + 2), by positivity, τ₀, hτ₀, fun τ hτ u hu huK => ?_⟩
  have hτ1 : 1 ≤ τ := hτ₀.trans hτ
  have hτ0 : 0 < τ := by linarith
  have hGs : ContDiff ℝ ∞ fun y => Real.exp (τ * wt l ψ y) := (contDiff_const.mul hφs).exp
  set v : Eu m → ℝ := fun y => Real.exp (τ * wt l ψ y) * u y with hv
  have hvs : ContDiff ℝ ∞ v := hGs.mul hu
  have hvu : tsupport v ⊆ tsupport u := closure_mono fun y hy => by
    rw [Function.mem_support] at hy ⊢
    intro h0
    exact hy (by rw [hv]; simp [h0])
  set F := field a (flow a (wt l ψ)) (en a (wt l ψ) (wt l ψ)) (ell a (wt l ψ)) ζ v (τ ^ 2) with hF
  have hFs : ∀ i, ContDiff ℝ ∞ (F i) := fun i => contDiff_field ha
    (fun i => contDiff_flow ha hφs i) (contDiff_en ha hφs hφs) (contDiff_ell ha hφs) hζ hvs _ i
  have hF0 : ∀ i, ∀ y, y ∉ K → F i y = 0 := by
    intro i y hy
    have e1 : y ∉ tsupport v := fun h => hy (huK (hvu h))
    have e2 : v y = 0 := image_eq_zero_of_notMem_tsupport e1
    simp [hF, field, en, flow, pd_eq_zero_of_tsupport e1, e2]
  have hFc : ∀ i, HasCompactSupport (F i) := fun i => HasCompactSupport.intro hK (hF0 i)
  have hFd : ∀ i, ∀ y, y ∉ K → pd i (F i) y = 0 := fun i y hy => pd_eq_zero (by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz using hF0 i z hz)
  have hint : ∀ {g : Eu m → ℝ}, ContDiff ℝ ∞ g → (∀ y, y ∉ K → g y = 0) → Integrable g :=
    fun hg h0 => hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have hpt : ∀ y, c / (2 * M + 2) *
      (Real.exp (τ * wt l ψ y) ^ 2 * (τ * ∑ i, pd i u y ^ 2 + τ ^ 3 * u y ^ 2)) ≤
        (Real.exp (τ * wt l ψ y) * ell a u y) ^ 2 + 2 * τ * ∑ i, pd i (F i) y := by
    intro y
    by_cases hy : y ∈ K
    swap
    · have e1 : y ∉ tsupport u := fun h => hy (huK h)
      have e2 : u y = 0 := image_eq_zero_of_notMem_tsupport e1
      simp [pd_eq_zero_of_tsupport e1, e2, ell_eq_zero_of_tsupport e1, hFd _ y hy]
    have e1 := h1 τ hτ v hvs y hy
    rw [← ell_conj ha hs hφs hu τ hv y] at e1
    refine le_trans ?_ e1
    set G := Real.exp (τ * wt l ψ y) with hG
    have e2 : ∀ i, G ^ 2 * pd i u y ^ 2 ≤
        2 * pd i v y ^ 2 + 2 * τ ^ 2 * v y ^ 2 * pd i (wt l ψ) y ^ 2 := by
      intro i
      have e3 : pd i v y = G * pd i u y + τ * pd i (wt l ψ) y * v y := by
        rw [hv, pd_mul hGs hu, pd_exp (contDiff_const.mul hφs), pd_const_mul _ hφs]
        ring
      have e4 : G * pd i u y = pd i v y - τ * pd i (wt l ψ) y * v y := by linarith
      rw [← mul_pow, e4]
      nlinarith [sq_nonneg (pd i v y + τ * pd i (wt l ψ) y * v y)]
    have e5 : G ^ 2 * ∑ i, pd i u y ^ 2 ≤
        2 * ∑ i, pd i v y ^ 2 + 2 * τ ^ 2 * v y ^ 2 * M := by
      have e6 : ∑ i, pd i (wt l ψ) y ^ 2 ≤ M := (le_abs_self _).trans (h2 y hy)
      calc G ^ 2 * ∑ i, pd i u y ^ 2 ≤
          ∑ i, (2 * pd i v y ^ 2 + 2 * τ ^ 2 * v y ^ 2 * pd i (wt l ψ) y ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => e2 i
        _ = 2 * ∑ i, pd i v y ^ 2 + 2 * τ ^ 2 * v y ^ 2 * ∑ i, pd i (wt l ψ) y ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by gcongr
    have e7 : G ^ 2 * u y ^ 2 = v y ^ 2 := by rw [hv, ← mul_pow]
    have hS : 0 ≤ ∑ i, pd i v y ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have e8 : G ^ 2 * (τ * ∑ i, pd i u y ^ 2 + τ ^ 3 * u y ^ 2) =
        τ * (G ^ 2 * ∑ i, pd i u y ^ 2) + τ ^ 3 * (G ^ 2 * u y ^ 2) := by ring
    rw [e8, e7]
    have e9 := mul_le_mul_of_nonneg_left e5 hτ0.le
    have e10 : 0 ≤ M * (τ * ∑ i, pd i v y ^ 2) := by positivity
    have e11 : 0 ≤ τ ^ 3 * v y ^ 2 := by positivity
    nlinarith
  have hsum : ∫ y, 2 * τ * ∑ i, pd i (F i) y = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint (contDiff_pd (hFs i)) (hFd i),
      Finset.sum_eq_zero fun i _ => integral_pd (hFs i) (hFc i), mul_zero]
  have i1 : Integrable fun y => (Real.exp (τ * wt l ψ y) * ell a u y) ^ 2 :=
    hint ((hGs.mul (contDiff_ell ha hu)).pow 2) fun y hy => by
      simp [ell_eq_zero_of_tsupport fun h => hy (huK h)]
  have i2 : Integrable fun y => 2 * τ * ∑ i, pd i (F i) y :=
    hint (contDiff_const.mul (contDiff_sum fun i => contDiff_pd (hFs i))) fun y hy => by
      simp [hFd _ y hy]
  have i3 : Integrable fun y => c / (2 * M + 2) *
      (Real.exp (τ * wt l ψ y) ^ 2 * (τ * ∑ i, pd i u y ^ 2 + τ ^ 3 * u y ^ 2)) :=
    hint (contDiff_const.mul ((hGs.pow 2).mul ((contDiff_const.mul
      (contDiff_sum fun i => (contDiff_pd hu).pow 2)).add (contDiff_const.mul (hu.pow 2)))))
      fun y hy => by
        have e1 : y ∉ tsupport u := fun h => hy (huK h)
        simp [pd_eq_zero_of_tsupport e1, image_eq_zero_of_notMem_tsupport e1]
  have h3 := integral_mono i3 (i1.add i2) hpt
  have h4 : ∫ y, ((Real.exp (τ * wt l ψ y) * ell a u y) ^ 2 + 2 * τ * ∑ i, pd i (F i) y) =
      ∫ y, (Real.exp (τ * wt l ψ y) * ell a u y) ^ 2 := by
    rw [integral_add i1 i2, hsum, add_zero]
  exact h3.trans h4.le

end Carl

end MegathrustSlipGauge
