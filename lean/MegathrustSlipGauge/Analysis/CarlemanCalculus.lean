-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Partial derivatives and the pointwise identity behind the Carleman estimate

For smooth functions on `ℝ^m` we define the partial derivatives, the operator
`L f = ∑ ∂_i (a_{ij} ∂_j f)` and the form `A(∇f, ∇g)`. The integration by parts in the proof of the
Carleman estimate is one pointwise identity for the divergence of an explicit vector field.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set

namespace MegathrustSlipGauge

/-- The Euclidean space of dimension `m`. -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

namespace Carl

variable {m : ℕ}

/-- The partial derivative `∂_i f` of a function on `ℝ^m`. -/
noncomputable def pd (i : Fin m) (f : Eu m → ℝ) : Eu m → ℝ :=
  fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))

/-- Partial derivatives of smooth functions are smooth. -/
@[fun_prop]
theorem contDiff_pd {i : Fin m} {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Finite sums of smooth functions are smooth. -/
@[fun_prop]
theorem contDiff_sum {ι : Type*} {s : Finset ι} {f : ι → Eu m → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ fun y => ∑ i ∈ s, f i y :=
  ContDiff.sum fun i _ => hf i

/-- The partial derivative of a sum. -/
theorem pd_add {i : Fin m} {f g : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (fun y => f y + g y) = fun y => pd i f y + pd i g y := by
  funext y
  simp [pd, fderiv_fun_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]

/-- The partial derivative of a difference. -/
theorem pd_sub {i : Fin m} {f g : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (fun y => f y - g y) = fun y => pd i f y - pd i g y := by
  funext y
  simp [pd, fderiv_fun_sub (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]

/-- The product rule. -/
theorem pd_mul {i : Fin m} {f g : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (fun y => f y * g y) = fun y => pd i f y * g y + f y * pd i g y := by
  funext y
  simp only [pd, fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  simp
  ring

theorem pd_const {i : Fin m} (c : ℝ) : pd i (fun _ => c) = fun _ => 0 := by
  funext y
  simp [pd]

/-- The partial derivative of a multiple. -/
theorem pd_const_mul {i : Fin m} (c : ℝ) {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) :
    pd i (fun y => c * f y) = fun y => c * pd i f y := by
  rw [pd_mul contDiff_const hf, pd_const]
  simp

/-- The partial derivative of a finite sum. -/
theorem pd_sum {ι : Type*} {i : Fin m} {s : Finset ι} {f : ι → Eu m → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) :
    pd i (fun y => ∑ j ∈ s, f j y) = fun y => ∑ j ∈ s, pd i (f j) y := by
  funext y
  simp [pd, fderiv_fun_sum fun j _ => (hf j).differentiable (by simp) y]

/-- The partial derivative of the exponential of a function. -/
theorem pd_exp {i : Fin m} {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) :
    pd i (fun y => Real.exp (f y)) = fun y => Real.exp (f y) * pd i f y := by
  funext y
  simp [pd, fderiv_exp (hf.differentiable (by simp) y)]

/-- Partial derivatives commute. -/
theorem pd_comm (i j : Fin m) {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) :
    pd i (pd j f) = pd j (pd i f) := by
  have h1 : ∀ (k l : Fin m) (y : Eu m), pd k (pd l f) y =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single l (1 : ℝ)) := by
    intro k l y
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    have h3 := (h2.hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single l (1 : ℝ)) y)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single l (1 : ℝ))) y _ = _
    rw [h3]
    simp
  funext y
  rw [h1, h1]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- A partial derivative vanishes where the function vanishes locally. -/
theorem pd_eq_zero {i : Fin m} {f : Eu m → ℝ} {y : Eu m} (hy : f =ᶠ[𝓝 y] fun _ => 0) :
    pd i f y = 0 := by
  simp [pd, hy.fderiv_eq]

theorem pd_congr {i : Fin m} {f g : Eu m → ℝ} {y : Eu m} (hy : f =ᶠ[𝓝 y] g) :
    pd i f =ᶠ[𝓝 y] pd i g := by
  filter_upwards [hy.fderiv (𝕜 := ℝ)] with z hz
  simp [pd, hz]

/-- The integral of a partial derivative of a function with compact support is zero. -/
theorem integral_pd {i : Fin m} {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ y, pd i f y = 0 := by
  change ∫ y, fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) = 0
  have h1 : Integrable fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) :=
    (contDiff_pd hf).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have h2 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Eu m => (1 : ℝ)) (g := f) (v := EuclideanSpace.single i (1 : ℝ)) (by simp)
    (by simpa using h1) (by simpa using h2) (fun _ _ => differentiableAt_const _)
    (fun y _ => hf.differentiable (by simp) y)
  simpa using h

/-! ### The operator and the form -/

variable (a : Fin m → Fin m → Eu m → ℝ)

/-- The vector field `(a ∇f)_i = ∑_j a_{ij} ∂_j f`. -/
noncomputable def flow (f : Eu m → ℝ) (i : Fin m) : Eu m → ℝ := fun y => ∑ j, a i j y * pd j f y

/-- The operator `L f = ∑ ∂_i (a_{ij} ∂_j f)`. -/
noncomputable def ell (f : Eu m → ℝ) : Eu m → ℝ := fun y => ∑ i, pd i (flow a f i) y

/-- The form `A(∇f, ∇g) = ∑ a_{ij} ∂_j f ∂_i g`. -/
noncomputable def en (f g : Eu m → ℝ) : Eu m → ℝ := fun y => ∑ i, flow a f i y * pd i g y

variable {a}

/-- The vector field `a ∇f` is smooth. -/
@[fun_prop]
theorem contDiff_flow (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin m) : ContDiff ℝ ∞ (flow a f i) := by
  unfold flow
  fun_prop

/-- The function `L f` is smooth. -/
@[fun_prop]
theorem contDiff_ell (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {f : Eu m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ell a f) := by
  unfold ell
  exact contDiff_sum fun i => contDiff_pd (contDiff_flow ha hf i)

/-- The form `A(∇f, ∇g)` is smooth. -/
@[fun_prop]
theorem contDiff_en (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {f g : Eu m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (en a f g) := by
  unfold en
  exact contDiff_sum fun i => (contDiff_flow ha hf i).mul (contDiff_pd hg)

/-- The form is symmetric. -/
theorem en_comm (hs : ∀ i j, a i j = a j i) (f g : Eu m → ℝ) (y : Eu m) :
    en a f g y = en a g f y := by
  simp only [en, flow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j]
  ring

/-- The derivative of the energy density `A(∇v, ∇v)`. -/
theorem pd_en (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i) {v : Eu m → ℝ}
    (hv : ContDiff ℝ ∞ v) (l : Fin m) (y : Eu m) :
    pd l (en a v v) y = ∑ i, ∑ j, pd l (a i j) y * pd j v y * pd i v y +
      2 * ∑ i, flow a v i y * pd i (pd l v) y := by
  have h1 : pd l (en a v v) = fun y => ∑ i, (pd l (flow a v i) y * pd i v y +
      flow a v i y * pd l (pd i v) y) := by
    unfold en
    rw [pd_sum fun i => (contDiff_flow ha hv i).mul (contDiff_pd hv)]
    funext z
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_mul (contDiff_flow ha hv i) (contDiff_pd hv)]
  have h2 : ∀ i, pd l (flow a v i) y = ∑ j, (pd l (a i j) y * pd j v y +
      a i j y * pd l (pd j v) y) := by
    intro i
    unfold flow
    rw [pd_sum fun j => (ha i j).mul (contDiff_pd hv)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_mul (ha i j) (contDiff_pd hv)]
  have h3 : ∑ i, ∑ j, a i j y * pd l (pd j v) y * pd i v y =
      ∑ i, flow a v i y * pd i (pd l v) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [flow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i, pd_comm l i hv]
    ring
  have h4 : ∑ i, flow a v i y * pd l (pd i v) y = ∑ i, flow a v i y * pd i (pd l v) y :=
    Finset.sum_congr rfl fun i _ => by rw [pd_comm l i hv]
  rw [h1]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  rw [h3, h4]
  ring

/-- The vector field whose divergence gives all integrations by parts in the Carleman estimate. -/
noncomputable def field (a : Fin m → Fin m → Eu m → ℝ) (X : Fin m → Eu m → ℝ)
    (Q R ζ v : Eu m → ℝ) (s : ℝ) (i : Fin m) : Eu m → ℝ := fun y =>
  flow a v i y * ((2 * ∑ l, X l y * pd l v y + R y * v y) + ζ y * v y) - X i y * en a v v y +
    s * (Q y * X i y * (v y * v y))

/-- The vector field in the divergence identity is smooth. -/
theorem contDiff_field (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {X : Fin m → Eu m → ℝ}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) {Q R ζ v : Eu m → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (hζ : ContDiff ℝ ∞ ζ) (hv : ContDiff ℝ ∞ v) (s : ℝ) (i : Fin m) :
    ContDiff ℝ ∞ (field a X Q R ζ v s i) := by
  have h1 := contDiff_flow ha hv i
  have h2 := contDiff_en ha hv hv
  unfold field
  fun_prop

/-- **The divergence identity.** Let the coefficients `a_{ij}` be smooth and symmetric, let `X`,
`Q`, `R`, `ζ` and `v` be smooth, and let `R` be the divergence of `X`. The divergence of the vector
field `field` is the expression on the right-hand side. The identity contains all integrations by
parts of the Carleman estimate. -/
theorem sum_pd_field (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i)
    {X : Fin m → Eu m → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i)) {Q R ζ v : Eu m → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (hRX : ∀ y, R y = ∑ i, pd i (X i) y)
    (hζ : ContDiff ℝ ∞ ζ) (hv : ContDiff ℝ ∞ v) (s : ℝ) (y : Eu m) :
    ∑ i, pd i (field a X Q R ζ v s i) y =
      (ell a v y + s * Q y * v y) * ((2 * ∑ l, X l y * pd l v y + R y * v y) + ζ y * v y) +
      (2 * ∑ i, ∑ l, flow a v i y * pd i (X l) y * pd l v y -
        ∑ l, X l y * ∑ i, ∑ j, pd l (a i j) y * pd j v y * pd i v y) + ζ y * en a v v y +
      v y * (∑ i, flow a v i y * (pd i R y + pd i ζ y)) +
      s * (∑ l, X l y * pd l Q y - ζ y * Q y) * (v y * v y) := by
  have h1 : ∀ i, pd i (field a X Q R ζ v s i) y =
      pd i (flow a v i) y * ((2 * ∑ l, X l y * pd l v y + R y * v y) + ζ y * v y) +
      (2 * (∑ l, flow a v i y * pd i (X l) y * pd l v y) +
        2 * (∑ l, X l y * (flow a v i y * pd i (pd l v) y)) +
        v y * (flow a v i y * (pd i R y + pd i ζ y)) +
        (R y + ζ y) * (flow a v i y * pd i v y)) -
      pd i (X i) y * en a v v y - X i y * pd i (en a v v) y +
      s * ((v y * v y) * (X i y * pd i Q y) + Q y * (v y * v y) * pd i (X i) y +
        2 * Q y * v y * (X i y * pd i v y)) := by
    intro i
    have e1 := contDiff_flow ha hv i
    have e2 := contDiff_en ha hv hv
    have e3 : ∀ l, ContDiff ℝ ∞ fun y => X l y * pd l v y := fun l => (hX l).mul (contDiff_pd hv)
    have e4 : pd i (fun y => ∑ l, X l y * pd l v y) y =
        ∑ l, pd i (X l) y * pd l v y + ∑ l, X l y * pd i (pd l v) y := by
      rw [pd_sum e3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [pd_mul (hX l) (contDiff_pd hv)]
    have e5 : pd i (field a X Q R ζ v s i) y =
        pd i (flow a v i) y * ((2 * ∑ l, X l y * pd l v y + R y * v y) + ζ y * v y) +
        flow a v i y * ((2 * pd i (fun y => ∑ l, X l y * pd l v y) y +
          (pd i R y * v y + R y * pd i v y)) + (pd i ζ y * v y + ζ y * pd i v y)) -
        (pd i (X i) y * en a v v y + X i y * pd i (en a v v) y) +
        s * ((pd i Q y * X i y + Q y * pd i (X i) y) * (v y * v y) +
          Q y * X i y * (pd i v y * v y + v y * pd i v y)) := by
      have hXi := hX i
      have e6 : ContDiff ℝ ∞ fun y => ∑ l, X l y * pd l v y := contDiff_sum e3
      unfold field
      rw [pd_add (by fun_prop) (by fun_prop), pd_sub (by fun_prop) (by fun_prop),
        pd_mul (by fun_prop) (by fun_prop), pd_add (by fun_prop) (by fun_prop),
        pd_add (by fun_prop) (by fun_prop), pd_const_mul _ e6, pd_mul hR hv, pd_mul hζ hv,
        pd_mul hXi e2, pd_const_mul _ (by fun_prop), pd_mul (by fun_prop) (by fun_prop),
        pd_mul hQ hXi, pd_mul hv hv]
    have e7 : ∑ l, flow a v i y * pd i (X l) y * pd l v y =
        flow a v i y * ∑ l, pd i (X l) y * pd l v y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e8 : ∑ l, X l y * (flow a v i y * pd i (pd l v) y) =
        flow a v i y * ∑ l, X l y * pd i (pd l v) y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e5, e4, e7, e8]
    ring
  have h2 : ∑ i, X i y * pd i (en a v v) y =
      ∑ l, X l y * ∑ i, ∑ j, pd l (a i j) y * pd j v y * pd i v y +
      2 * ∑ i, ∑ l, X l y * (flow a v i y * pd i (pd l v) y) := by
    simp only [pd_en ha hs hv, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    ring
  conv_lhs => simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [h2, ← hRX]
  change _ = (∑ i, pd i (flow a v i) y + s * Q y * v y) * _ + _ + ζ y * en a v v y + _ + _
  have h3 : ∑ i, flow a v i y * pd i v y = en a v v y := rfl
  rw [h3]
  ring

/-- **Conjugation with the weight.** Let the coefficients `a_{ij}` be smooth and symmetric, and let
`φ` and `u` be smooth. For `v = e^{τφ} u` the function `e^{τφ} L u` is
`L v + τ² A(∇φ, ∇φ) v - τ (2 A(∇φ, ∇v) + (L φ) v)`. -/
theorem ell_conj (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i)
    {φ u : Eu m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) (τ : ℝ) {v : Eu m → ℝ}
    (hv : v = fun y => Real.exp (τ * φ y) * u y) (y : Eu m) :
    Real.exp (τ * φ y) * ell a u y = (ell a v y + τ ^ 2 * en a φ φ y * v y) -
      τ * (2 * ∑ l, flow a φ l y * pd l v y + ell a φ y * v y) := by
  have hG : ContDiff ℝ ∞ fun y => Real.exp (τ * φ y) := (contDiff_const.mul hφ).exp
  have h1 : ∀ j, pd j v = fun y => Real.exp (τ * φ y) * (pd j u y + τ * (pd j φ y * u y)) := by
    intro j
    rw [hv, pd_mul hG hu, pd_exp (contDiff_const.mul hφ), pd_const_mul _ hφ]
    funext z
    ring
  have h2 : ∀ i, flow a v i =
      fun y => Real.exp (τ * φ y) * (flow a u i y + τ * (flow a φ i y * u y)) := by
    intro i
    funext z
    simp only [flow, h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ i, pd i (flow a v i) y = Real.exp (τ * φ y) *
      (τ * (flow a u i y * pd i φ y) + τ ^ 2 * u y * (flow a φ i y * pd i φ y) +
        pd i (flow a u i) y + τ * u y * pd i (flow a φ i) y + τ * (flow a φ i y * pd i u y)) := by
    intro i
    have e1 := contDiff_flow ha hu i
    have e2 := contDiff_flow ha hφ i
    rw [h2 i, pd_mul hG (by fun_prop), pd_exp (contDiff_const.mul hφ), pd_const_mul _ hφ,
      pd_add e1 (by fun_prop), pd_const_mul _ (by fun_prop), pd_mul e2 hu]
    ring
  have h4 : ell a v y = Real.exp (τ * φ y) * (τ * en a u φ y + τ ^ 2 * u y * en a φ φ y +
      ell a u y + τ * u y * ell a φ y + τ * en a φ u y) := by
    change ∑ i, pd i (flow a v i) y = _
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have h5 : ∑ l, flow a φ l y * pd l v y =
      Real.exp (τ * φ y) * (en a φ u y + τ * u y * en a φ φ y) := by
    simp only [h1, en, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h6 : v y = Real.exp (τ * φ y) * u y := by rw [hv]
  rw [h4, h5, h6, en_comm hs u φ y]
  ring

end Carl

end MegathrustSlipGauge
