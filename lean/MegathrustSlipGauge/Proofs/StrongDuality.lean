-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

public import MegathrustSlipGauge.Proofs.Profile
public import MegathrustSlipGauge.Proofs.FiniteCone
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

open Metric

/-- Separate the open misfit ball and the strictly better objective values from the
image of the mechanical polytope. Only the misfit inequality needs strict slack. -/
private theorem separate_misfit {Y X : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [AddCommGroup X] [Module ℝ X]
    (K : Set X) (hK : Convex ℝ K) (B : X →ₗ[ℝ] Y) (b : Y) (c : X →ₗ[ℝ] ℝ)
    (L ρ : ℝ) (hρ : 0 < ρ) (hsl : ∃ x ∈ K, ‖b + B x‖ < ρ)
    (hl' : ∀ x ∈ K, ‖b + B x‖ ≤ ρ → L ≤ c x) :
    ∃ w : Y, ∀ x ∈ K, L + ⟪w,b⟫ + ρ * ‖w‖ ≤ c x - ⟪w, B x⟫ := by
  let S := ball (0 : Y) ρ
  have hc : Convex ℝ S := convex_ball _ _
  have ho : IsOpen S := isOpen_ball
  have hl (x : X) (hx : x ∈ K) (hs : b + B x ∈ S) : L ≤ c x :=
    hl' x hx (by simpa [S,mem_ball] using (mem_ball.mp hs).le)
  let A := (-c).prod B
  let U := Set.Ioi (0 : ℝ) ×ˢ S
  let V := (fun z => (L, b) + z) '' (A '' K)
  have hu : Convex ℝ U := (convex_Ioi _).prod hc
  have hv : Convex ℝ V := (hK.linear_image A).translate _
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro _ ⟨hle, hs⟩ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hl x hx hs).not_gt (sub_pos.mp (show 0 < L - c x from hle))
  obtain ⟨g, r, hg, hg'⟩ := geometric_hahn_banach_open hu (isOpen_Ioi.prod ho) hv hd
  let d := -g (1, 0)
  let F := -(g.comp (ContinuousLinearMap.inr ℝ ℝ Y))
  have hsplit (a : ℝ) (y : Y) : -g (a, y) = d * a + F y := by
    change -g (a, y) = -g (1, (0 : Y)) * a + -g (0, y)
    rw [show (a, y) = a • ((1 : ℝ), (0 : Y)) + (0, y) by simp, map_add, map_smul]
    simp only [smul_eq_mul]
    ring
  have hv' (x : X) (hx : x ∈ K) : d * (L - c x) + F (b + B x) ≤ -r := by
    rw [← hsplit]
    exact neg_le_neg (hg' _ ⟨A x, ⟨x, hx, rfl⟩, rfl⟩)
  have hu' (a : ℝ) (ha : 0 < a) (y : Y) (hy : y ∈ S) : -r < d * a + F y := by
    rw [← hsplit]
    exact neg_lt_neg (hg _ ⟨ha, hy⟩)
  obtain ⟨x₀, hm₀, hx₀⟩ := hsl
  have hd' : 0 < d := by
    let a := max 0 (L - c x₀) + 1
    have ha : 0 < a := by unfold a; linarith [le_max_left (0 : ℝ) (L - c x₀)]
    have hab : L - c x₀ < a := by unfold a; linarith [le_max_right (0 : ℝ) (L - c x₀)]
    by_contra! h
    linarith only [mul_le_mul_of_nonpos_left hab.le h, hv' x₀ hm₀, hu' a ha _ (by simpa [S, mem_ball] using hx₀)]
  let w := (InnerProductSpace.toDual ℝ Y).symm (d⁻¹ • F)
  have hi (z : Y) : ⟪w,z⟫ = d⁻¹ * F z := by
    unfold w
    rw [InnerProductSpace.toDual_symm_apply, _root_.smul_apply, smul_eq_mul]
  obtain ⟨z, hz, he⟩ : ∃ z : Y, ‖z‖ ≤ ρ ∧ ⟪w,z⟫ = -(ρ * ‖w‖) := by
    by_cases h : w = 0
    · exact ⟨0, by simpa using hρ.le, by simp [h]⟩
    have hw := norm_pos_iff.mpr h
    refine ⟨-(ρ / ‖w‖) • w, ?_, ?_⟩
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw.ne']
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
  have hcl : closure U ⊆ {a | g a ≤ r} :=
    closure_minimal (fun a ha => (hg a ha).le) (isClosed_le g.continuous continuous_const)
  have h0 : ((0 : ℝ), z) ∈ closure U := by
    simp only [U,S,closure_prod_eq,closure_Ioi,closure_ball _ hρ.ne',
      Set.mem_prod,Set.mem_Ici,mem_closedBall,dist_zero_right]
    exact ⟨le_rfl,hz⟩
  have hz' : g ((0 : ℝ), z) ≤ r := hcl h0
  refine ⟨w, fun x hx => ?_⟩
  have hc' := hv' x hx
  rw [map_add] at hc'
  rw [hi] at he
  field_simp at he
  rw [hi, hi]
  field_simp
  linarith only [hc',hz',hsplit 0 z,he]

/-- A linear functional on the affine coefficient space is evaluation against
a homogenized point. -/
private theorem split_coefficients [Fintype ι] (f : ((ι → ℝ) × ℝ) →L[ℝ] ℝ) :
    ∃ (x : ι → ℝ) (t : ℝ), ∀ a b, f (a,b) = a ⬝ᵥ x + b * t := by
  classical
  let g := f.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)
  let x := fun i => g (Pi.single i 1)
  refine ⟨x, f (0,1), fun a b => ?_⟩
  have he : g a = a ⬝ᵥ x := by
    have ha : a = ∑ i, a i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      g a = g (∑ i, a i • (Pi.single i 1 : ι → ℝ)) := congrArg g ha
      _ = _ := by simp [map_sum, x, dotProduct]
  rw [← he]
  change f (a,b) = f (a,0) + b * f (0,1)
  rw [show (a,b) = (a,(0 : ℝ)) + b • ((0 : ι → ℝ),(1 : ℝ)) by simp, map_add, map_smul,
    smul_eq_mul]

/-- Affine Farkas lemma for the stress-shadow polytope. Its box inequalities give
a strictly positive homogenizing coordinate for any strict separator, even when
the stress inequalities have no simultaneous strict feasible point. -/
private theorem mechanical_farkas [Fintype ι] [Nonempty ι]
    (V : ℝ) (hv : 0 < V) (S : Matrix ι ι ℝ) (a : ι → ℝ) (b : ℝ)
    (h : ∀ s ∈ kmech V S, b ≤ a ⬝ᵥ s) :
    ∃ al be ga : ι → ℝ, 0 ≤ al ∧ 0 ≤ be ∧ 0 ≤ ga ∧
      Sᵀ *ᵥ ga + al - be = a ∧ V * ∑ i, be i = -b := by
  classical
  let lo := fun c : ι ⊕ ι ⊕ ι → ℝ => fun i => c (.inl i)
  let up := fun c : ι ⊕ ι ⊕ ι → ℝ => fun i => c (.inr (.inl i))
  let st := fun c : ι ⊕ ι ⊕ ι → ℝ => fun i => c (.inr (.inr i))
  let A : (ι ⊕ ι ⊕ ι → ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun := fun c => (Sᵀ *ᵥ st c + lo c - up c, V * ∑ i, up c i)
      map_add' := by
        intro x y
        simp only [st,lo,up, Pi.add_apply, ← Pi.add_def, mulVec_add,
          Finset.sum_add_distrib, mul_add, Prod.mk_add_mk]
        congr 1
        abel
      map_smul' := by
        intro r x
        simp only [st,lo,up, Pi.smul_apply, ← Pi.smul_def, mulVec_smul,
          ← Finset.smul_sum, RingHom.id_apply]
        ext <;> simp [smul_eq_mul,mul_left_comm,Finset.mul_sum,mul_sub,mul_add] }
  suffices hmem : (a,-b) ∈ A '' Set.Ici 0 by
    obtain ⟨c,hc,hc'⟩ := hmem
    exact ⟨lo c,up c,st c,fun i => hc (.inl i),fun i => hc (.inr (.inl i)),
      fun i => hc (.inr (.inr i)),congrArg Prod.fst hc',congrArg Prod.snd hc'⟩
  by_contra hn
  obtain ⟨f,r,hf,hp⟩ := geometric_hahn_banach_point_closed ((convex_Ici _).linear_image A)
    (orthant_image_closed A) hn
  have hr : r < 0 := by simpa using hp _ (Set.mem_image_of_mem A (Set.mem_Ici.mpr (le_refl (0 : ι ⊕ ι ⊕ ι → ℝ))))
  have hpos (c : ι ⊕ ι ⊕ ι → ℝ) (hc : 0 ≤ c) : 0 ≤ f (A c) := by
    by_contra! hneg
    let q := r / f (A c)
    have hq : 0 ≤ q := div_nonneg_of_nonpos hr.le hneg.le
    have hz := hp _ (Set.mem_image_of_mem A (Set.mem_Ici.mpr (smul_nonneg hq hc)))
    rw [map_smul,map_smul,smul_eq_mul,show q * f (A c) = r from div_mul_cancel₀ _ hneg.ne] at hz
    exact (lt_irrefl _ hz)
  obtain ⟨x,t,he⟩ := split_coefficients f
  have hp' (al be ga : ι → ℝ) (ha : 0 ≤ al) (hb : 0 ≤ be) (hg : 0 ≤ ga) :
      0 ≤ ga ⬝ᵥ (S *ᵥ x) + al ⬝ᵥ x - be ⬝ᵥ x + (V * ∑ i, be i) * t := by
    have hc : 0 ≤ Sum.elim al (Sum.elim be ga) := by
      rintro (i|i|i)
      · exact ha i
      · exact hb i
      · exact hg i
    have hz := hpos _ hc
    change 0 ≤ f (Sᵀ *ᵥ ga + al - be, V * ∑ i, be i) at hz
    rwa [he, sub_dotProduct, add_dotProduct, mulVec_transpose, ← dotProduct_mulVec] at hz
  have hn' (i : ι) : 0 ≤ (Pi.single i 1 : ι → ℝ) := by
    intro j
    by_cases h : j = i <;> simp [h]
  have hx (i : ι) : 0 ≤ x i := by simpa using hp' _ 0 0 (hn' i) le_rfl le_rfl
  have hs (i : ι) : 0 ≤ (S *ᵥ x) i := by simpa using hp' 0 0 _ le_rfl le_rfl (hn' i)
  have hu (i : ι) : x i ≤ V * t := by
    have hh := hp' 0 _ 0 le_rfl (hn' i) le_rfl
    simp [Pi.single_apply,dotProduct] at hh
    linarith
  have hbad := hf.trans hr
  rw [he, neg_mul] at hbad
  have hxt : x ≠ 0 ∨ t ≠ 0 := by
    by_contra! hz
    simp [hz.1,hz.2] at hbad
  have ht : 0 < t := by
    by_contra! hle
    have hzero : x = 0 := funext fun i =>
      le_antisymm ((hu i).trans (mul_nonpos_of_nonneg_of_nonpos hv.le hle)) (hx i)
    have hneq := hxt.resolve_left (not_not.mpr hzero)
    let i := Classical.arbitrary ι
    exact (mul_neg_of_pos_of_neg hv (lt_of_le_of_ne hle hneq)).not_ge ((hx i).trans (hu i))
  have hs' : t⁻¹ • x ∈ kmech V S := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [Pi.smul_apply,smul_eq_mul]
      exact ⟨mul_nonneg (inv_pos.mpr ht).le (hx i),
        (inv_mul_le_iff₀ ht).mpr (by rw [mul_comm]; exact hu i)⟩
    · rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr ht).le (hs i)
  have hvalid := h _ hs'
  rw [dotProduct_smul,smul_eq_mul,le_inv_mul_iff₀ ht] at hvalid
  linarith

theorem thm2_2_every_bound_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) (L : ℝ)
    (hL : ∀ s ∈ feasRho Vpl S Sig G uobs rho, L ≤ c ⬝ᵥ s) :
    ∃ w al be ga, IsDualWitness S G c w al be ga ∧ dualBound Vpl Sig uobs rho w be = L := by
  obtain ⟨W,_,hm,hd⟩ := whitening Sig hSig
  let B := W.comp G.mulVecLin
  let obj : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => c ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hnorm (x : ι → ℝ) : ‖W uobs + B x‖ = mahal Sig (uobs + G *ᵥ x) := by
    rw [hm, map_add]
    rfl
  have hsl : ∃ x ∈ kmech Vpl S, ‖W uobs + B x‖ < rho := by
    simpa only [hnorm] using hslater
  have hl (x) (hx : x ∈ kmech Vpl S) (hn : ‖W uobs + B x‖ ≤ rho) : L ≤ obj x :=
    hL x ⟨hx, (hnorm x) ▸ hn⟩
  obtain ⟨z,hz⟩ := separate_misfit _ (mech_geometry Vpl S).1 B (W uobs) obj L rho hrho hsl hl
  obtain ⟨w,hw,hw'⟩ := hd z
  have he (x) (hx : x ∈ kmech Vpl S) :
      L + w ⬝ᵥ uobs + rho * Real.sqrt (w ⬝ᵥ (Sig *ᵥ w)) ≤ (c - Gᵀ *ᵥ w) ⬝ᵥ x := by
    have h := hz x hx
    change L + ⟪z,W uobs⟫ + rho * ‖z‖ ≤ c ⬝ᵥ x - ⟪z,W (G *ᵥ x)⟫ at h
    rw [hw,hw,hw'] at h
    rwa [sub_dotProduct,mulVec_transpose,← dotProduct_mulVec]
  obtain ⟨al,be,ga,ha,hb,hg,hc,hv⟩ := mechanical_farkas Vpl hV S _ _ he
  refine ⟨w,al,be,ga,⟨ha,hb,hg,?_⟩,?_⟩
  · rw [add_assoc, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, hc, add_sub_cancel]
  · unfold dualBound
    linarith only [hv]

theorem thm2_1_zero_gap_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) :
    (∃ s ∈ feasRho Vpl S Sig G uobs rho, ∃ w al be ga, IsDualWitness S G c w al be ga ∧
        dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) ∧
      (∃ s ∈ feasRho Vpl S Sig G uobs rho, ∃ w al be ga, IsDualWitness S G (-c) w al be ga ∧
        -dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) := by
  obtain ⟨s0,hs0,hstrict⟩ := hslater
  have hn : (feasRho Vpl S Sig G uobs rho).Nonempty := ⟨s0,hs0,hstrict.le⟩
  obtain ⟨s,hs,r,hr,hopt⟩ := thm2_1_attained_proof Vpl S Sig hSig G uobs rho c hn
  have hall := thm2_2_every_bound_proof Vpl hV S Sig hSig G uobs rho hrho
  have hsl : ∃ x ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ x) < rho := ⟨s0,hs0,hstrict⟩
  refine ⟨⟨s,hs,hall c hsl _ (fun x hx => (hopt x hx).1)⟩,r,hr,?_⟩
  obtain ⟨w,al,be,ga,hw,he⟩ := hall (-c) hsl (-(c ⬝ᵥ r)) (fun x hx => by
    rw [neg_dotProduct]
    exact neg_le_neg (hopt x hx).2)
  exact ⟨w,al,be,ga,hw,by rw [he, neg_neg]⟩

end MegathrustSlipGauge
