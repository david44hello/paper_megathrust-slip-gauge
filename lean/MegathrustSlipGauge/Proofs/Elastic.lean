-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

theorem thm1_1_proof [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : (ι → ℝ) →ₗ[ℝ] E) :
    (gram U).IsHermitian ∧ (∀ s : ι → ℝ, (1 / 2 : ℝ) * (s ⬝ᵥ (gram U *ᵥ s)) = (1 / 2 : ℝ) * ‖U s‖ ^ 2)
      ∧ ((∀ s, U s = 0 → s = 0) → (gram U).PosDef) := by
  have hherm : (gram U).IsHermitian := by
    ext i j
    simp [gram, real_inner_comm]
  have hx (s : ι → ℝ) : s ⬝ᵥ (gram U *ᵥ s) = ‖U s‖ ^ 2 := by
    have hs : U s = ∑ i, s i • U (Pi.single i 1) := by
      have he : (∑ i, s i • (Pi.single i 1 : ι → ℝ)) = s := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      simpa [map_sum] using congrArg U he.symm
    rw [← real_inner_self_eq_norm_sq, hs]
    simp only [gram, mulVec, dotProduct, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, mul_comm _ (s j)]
  refine ⟨hherm, fun s => by rw [hx], fun hk => ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos hherm fun s hs => ?_
  have hne : U s ≠ 0 := fun h => hs (hk _ h)
  simpa only [star_trivial, hx] using pow_pos (norm_pos_iff.mpr hne) 2

theorem thm1_2_proof [Fintype ι] [DecidableEq ι] (KHS KWS : Matrix ι ι ℝ) (hHS : KHS.IsHermitian)
    (hWS : KWS.IsHermitian) (eUp eLow : (ι → ℝ) → ℝ) (hMin : ∀ s, s ⬝ᵥ (KHS *ᵥ s) ≤ eUp s)
    (hSplit : ∀ s, s ⬝ᵥ (KWS *ᵥ s) = eUp s + eLow s) (hUC : ∀ s, s ≠ 0 → 0 < eLow s)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) :
    (KWS - KHS).PosDef ∧ ∀ i, basisAvg A KHS i i < basisAvg A KWS i i := by
  have hpd : (KWS - KHS).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (hWS.sub hHS) fun s hs => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, hSplit]
    linarith only [hMin s, hUC s hs]
  refine ⟨hpd, fun i => ?_⟩
  simp only [basisAvg, diagonal_mul]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (hpd.diag_pos (i := i))) (inv_pos.mpr (hA i))

section
variable [Fintype ι] {S : Matrix ι ι ℝ} {d : ι → ℝ}

/-- If the load is nonnegative, the negative part of the displacement has nonpositive
weighted energy, hence vanishes. Symmetry is unnecessary for this step. -/
private theorem weighted_maximum
    (hd : ∀ i, 0 < d i)
    (hQ : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * (d i * (S *ᵥ x) i))
    (hZ : ∀ i j, i ≠ j → S i j ≤ 0)
    {v : ι → ℝ} (hv : 0 ≤ S *ᵥ v) : 0 ≤ v := by
  let x : ι → ℝ := fun i => max (-v i) 0
  have hx : x = 0 := by
    by_contra h
    refine not_le_of_gt (hQ x h) (Finset.sum_nonpos fun i _ => ?_)
    by_cases hi : 0 ≤ v i
    · simp [x, max_eq_right (neg_nonpos.mpr hi)]
    refine mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (mul_nonpos_of_nonneg_of_nonpos (hd i).le ?_)
    have hsum : (S *ᵥ (x + v)) i ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp [x, max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
      · exact mul_nonpos_of_nonpos_of_nonneg (hZ i j hij)
          (neg_le_iff_add_nonneg.mp (le_max_left _ _))
    rw [mulVec_add, Pi.add_apply] at hsum
    exact le_trans (le_add_of_nonneg_right (hv i)) hsum
  intro i
  have hxi : max (-v i) 0 = 0 := congrFun hx i
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq hxi)

variable [DecidableEq ι]

/-- Inverse positivity, strict at every pair joined by a chain of negative interactions. -/
private theorem weighted_inverse
    (hd : ∀ i, 0 < d i)
    (hQ : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * (d i * (S *ᵥ x) i))
    (hZ : ∀ i j, i ≠ j → S i j ≤ 0) :
    IsUnit S ∧ (∀ i j, 0 ≤ S⁻¹ i j) ∧
      ∀ i j, Relation.ReflTransGen (fun a b => S a b < 0) i j → 0 < S⁻¹ i j := by
  have hu : IsUnit S := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y hxy
    by_contra h
    have hp := hQ (x - y) (sub_ne_zero.mpr h)
    simp [mulVec_sub, hxy] at hp
  have hmul := S.mul_nonsing_inv ((isUnit_iff_isUnit_det S).mp hu)
  have hcol (j : ι) : S *ᵥ ((S⁻¹).col j) = Pi.single j 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, hmul, one_mulVec]
  have hnn (i j : ι) : 0 ≤ S⁻¹ i j := by
    apply weighted_maximum hd hQ hZ (v := (S⁻¹).col j) _ i
    rw [hcol]
    intro k
    by_cases hkj : k = j <;> simp [hkj]
  refine ⟨hu, hnn, fun i j path => ?_⟩
  have hn (a : ι) (ha : S⁻¹ a j = 0) (k : ι) : S a k * S⁻¹ k j ≤ 0 := by
    by_cases hak : a = k
    · subst k; simp [ha]
    exact mul_nonpos_of_nonpos_of_nonneg (hZ a k hak) (hnn k j)
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    by_contra! h
    have bad : (S *ᵥ (S⁻¹).col j) j ≤ 0 :=
      Finset.sum_nonpos fun k _ => hn j (le_antisymm h (hnn j j)) k
    simp [hcol] at bad
    exact one_pos.not_ge bad
  | @head a b hab _ ih =>
    by_contra! h
    have bad : (S *ᵥ (S⁻¹).col j) a < 0 :=
      Finset.sum_neg' (fun k _ => hn a (le_antisymm h (hnn a j)) k)
        ⟨b, Finset.mem_univ _, mul_neg_of_neg_of_pos hab ih⟩
    rw [hcol] at bad
    by_cases haj : a = j <;> simp [haj] at bad
    exact one_pos.le.not_gt bad

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

/-- Pass from a row-weighted energy matrix to the same condition on any principal block. -/
private theorem principal_energy
    (hK : (diagonal d * S).PosDef) (a : α → ι) (ha : Function.Injective a)
    (x : α → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, x i * (d (a i) * (S.submatrix a a *ᵥ x) i) := by
  have he : (diagonal d * S).submatrix a a = diagonal (d ∘ a) * S.submatrix a a := by
    ext i j
    simp [diagonal_mul]
  have hp := (hK.submatrix ha).dotProduct_mulVec_pos hx
  rw [he, ← mulVec_mulVec] at hp
  simpa [dotProduct, mulVec_diagonal] using hp


private theorem scaled_energy {A : ι → ℝ} {K : Matrix ι ι ℝ}
    (hA : ∀ i, 0 < A i) (hK : K.PosDef) : (diagonal A * basisAvg A K).PosDef := by
  have he : diagonal A * basisAvg A K = K := by
    ext i j
    simp [basisAvg, diagonal_mul, mul_inv_cancel_left₀ (hA i).ne']
  rwa [he]

omit [DecidableEq ι] in
private theorem block_load (S : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p] (s : ι → ℝ) :
    blockAA S p *ᵥ (fun i => s i.1) + blockAB S p *ᵥ (fun j => s j.1) =
    (fun i : {i // p i} => (S *ᵥ s) i.1) := by
  ext i
  exact Fintype.sum_subtype_add_sum_subtype p (fun j => S i.1 j * s j)
end


theorem thm1_3_eigenvalues_proof [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (lam : ℂ) (v : ι → ℂ) (hv : v ≠ 0)
    (heig : (basisAvg A K).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    lam.im = 0 ∧ 0 < lam.re := by
  let x := fun i => (v i).re
  let y := fun i => (v i).im
  let S := basisAvg A K
  have hs (z : ι → ℝ) (i : ι) : (K *ᵥ z) i = A i * (S *ᵥ z) i := by
    simp only [S, basisAvg, ← mulVec_mulVec, mulVec_diagonal, mul_inv_cancel_left₀ (hA i).ne']
  have hre (i : ι) : (K *ᵥ x) i = A i * (lam.re * x i - lam.im * y i) := by
    rw [hs]
    congr 1
    simpa [mulVec, dotProduct, S, x, y, Complex.mul_re] using congrArg Complex.re (congrFun heig i)
  have him (i : ι) : (K *ᵥ y) i = A i * (lam.re * y i + lam.im * x i) := by
    rw [hs]
    congr 1
    simpa [mulVec, dotProduct, S, x, y, Complex.mul_im] using congrArg Complex.im (congrFun heig i)
  have hsym : Kᵀ = K := by simpa using hK.isHermitian.eq
  have hcross : x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  let q := ∑ i, A i * (x i ^ 2 + y i ^ 2)
  have hq : 0 < q := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
    change v k ≠ 0 at hk
    have hvk : 0 < x k ^ 2 + y k ^ 2 := by
      simpa [Complex.normSq_apply, x, y, sq] using Complex.normSq_pos.mpr hk
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hA _).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      ⟨k, mem_univ _, mul_pos (hA _) hvk⟩
  have hu : lam.im * q = x ⬝ᵥ (K *ᵥ y) - y ⬝ᵥ (K *ᵥ x) := by
    simp only [q, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [him, hre]
    ring
  have hr : lam.re * q = x ⬝ᵥ (K *ᵥ x) + y ⬝ᵥ (K *ᵥ y) := by
    simp only [q, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [him, hre]
    ring
  rw [hcross, sub_self] at hu
  refine ⟨(mul_eq_zero.mp hu).resolve_right hq.ne', pos_of_mul_pos_left ?_ hq.le⟩
  rw [hr]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro he
      apply hv
      ext i
      exact Complex.ext (congrFun hx i) (congrFun he i)
    simpa [hx] using hK.dotProduct_mulVec_pos hy
  · exact add_pos_of_pos_of_nonneg (by simpa using hK.dotProduct_mulVec_pos hx)
      (by simpa using hK.posSemidef.dotProduct_mulVec_nonneg y)

theorem thm1_3_mmatrix_proof [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) :
    IsNonsingMMatrix (basisAvg A K) := by
  have hq := principal_energy (scaled_energy hA hK) id Function.injective_id
  obtain ⟨hu, hnn, _⟩ := weighted_inverse hA hq hZ
  exact ⟨hZ, (isUnit_iff_isUnit_det _).mp hu, hnn⟩

theorem thm1_3_inv_pos_proof [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (i j : ι)
    (hpath : Relation.ReflTransGen (fun a b => a ≠ b ∧ basisAvg A K a b ≠ 0) i j) :
    0 < (basisAvg A K)⁻¹ i j := by
  have hq := principal_energy (scaled_energy hA hK) id Function.injective_id
  apply (weighted_inverse hA hq hZ).2.2 i j
  exact Relation.ReflTransGen.mono (fun a b h => lt_of_le_of_ne (hZ a b h.1) h.2) i j hpath

theorem thm1_3_blocks_proof [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] :
    IsUnit (blockAA (basisAvg A K) p).det ∧ (∀ a b, 0 ≤ (blockAA (basisAvg A K) p)⁻¹ a b) ∧
      ∀ a b, 0 ≤ -blockAB (basisAvg A K) p a b := by
  let a : {i // p i} → ι := Subtype.val
  have hq := principal_energy (scaled_energy hA hK) a Subtype.val_injective
  have hza : IsZMatrix (blockAA (basisAvg A K) p) :=
    fun i j hij => hZ _ _ (Subtype.val_injective.ne hij)
  obtain ⟨hu, hnn, _⟩ := weighted_inverse (fun i => hA (a i)) hq hza
  exact ⟨(isUnit_iff_isUnit_det _).mp hu, hnn,
    fun i j => neg_nonneg.mpr (hZ _ _ (fun he => j.2 (he ▸ i.2)))⟩

theorem thm1_3_shadow_proof [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (s : ι → ℝ) (hfree : ∀ i, p i → (basisAvg A K *ᵥ s) i = 0)
    (hB : ∀ j, ¬ p j → 0 ≤ s j) :
    (fun i : {i // p i} => s i.1) = shadow (basisAvg A K) p s ∧
      0 ≤ shadow (basisAvg A K) p s := by
  let S := basisAvg A K
  obtain ⟨hu, hnn, hab⟩ := thm1_3_blocks_proof K hK A hA hZ p
  have he : blockAA S p *ᵥ (fun i => s i.1) = -(blockAB S p *ᵥ (fun j => s j.1)) := by
    rw [← add_eq_zero_iff_eq_neg, block_load]
    exact funext fun i => hfree _ i.2
  have hb : -(blockAB S p *ᵥ (fun j => s j.1)) ≥ 0 := by
    apply neg_nonneg.mpr
    intro i
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp (hab i j)) (hB _ j.2)
  have hsol : (fun i : {i // p i} => s i.1) = shadow S p s := by
    have h := congrArg (fun z => (blockAA S p)⁻¹ *ᵥ z) he
    simpa only [mulVec_mulVec, nonsing_inv_mul (blockAA S p) hu, one_mulVec, mulVec_neg, shadow] using h
  refine ⟨hsol, ?_⟩
  rw [← hsol]
  exact weighted_maximum (fun i : {i // p i} => hA i.1)
    (principal_energy (scaled_energy hA hK) Subtype.val Subtype.val_injective)
    (fun _ _ hn => hZ _ _ (Subtype.val_injective.ne hn)) (he.symm ▸ hb)

theorem thm1_4_proof [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (Vpl : ℝ) (s : ι → ℝ) (hover : ∃ k, Vpl < shadow (basisAvg A K) p s k)
    (hcap : ∀ i, p i → s i ≤ Vpl) :
    ∃ j, p j ∧ (basisAvg A K *ᵥ s) j < 0 := by
  let S := basisAvg A K
  obtain ⟨k, hk⟩ := hover
  have hu := (thm1_3_blocks_proof K hK A hA hZ p).1
  by_contra! hn
  have hd : 0 ≤ blockAA S p *ᵥ ((fun i => s i.1) - shadow S p s) := by
    rw [mulVec_sub, shadow, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, sub_neg_eq_add, block_load]
    exact fun i => hn i.1 i.2
  have hm := weighted_maximum (fun i : {i // p i} => hA i.1)
    (principal_energy (scaled_energy hA hK) Subtype.val Subtype.val_injective)
    (fun _ _ h => hZ _ _ (Subtype.val_injective.ne h)) hd
  exact hk.not_ge ((sub_nonneg.mp hm k).trans (hcap k.1 k.2))

end MegathrustSlipGauge
