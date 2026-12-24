-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

public import MegathrustSlipGauge.Proofs.Relocking
public import MegathrustSlipGauge.Proofs.FiniteCone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

private theorem compact_relocking [Fintype ι] {μ : Type*} [Fintype μ] (cap : ℝ) :
    IsCompact {r : μ → ι → ℝ | (∀ m, 0 ≤ r m) ∧ ∀ i, ∑ m, r m i ≤ cap} := by
  let S := {r : μ → ι → ℝ | (∀ m, 0 ≤ r m) ∧ ∀ i, ∑ m, r m i ≤ cap}
  have hc : IsClosed S := by
    have he : S = Set.Ici 0 ∩ ⋂ i, {r : μ → ι → ℝ | ∑ m, r m i ≤ cap} := by
      ext r
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
      rfl
    rw [he]
    refine isClosed_Ici.inter (isClosed_iInter fun i => isClosed_le ?_ continuous_const)
    fun_prop
  apply (isCompact_Icc (a := 0) (b := fun _ : μ => fun _ : ι => cap)).of_isClosed_subset hc
  rintro r ⟨hp,hc'⟩
  refine ⟨hp, fun m i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => r j i) (fun j _ => hp j i) (mem_univ m)).trans (hc' i)

theorem thm3_anull_closed_convex_proof [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (cap : ℝ) :
    IsClosed (anull Gaft Gdip R cap) ∧ Convex ℝ (anull Gaft Gdip R cap) := by
  refine ⟨?_, anull_convex Gaft Gdip R cap⟩
  let A : ((μ × α) ⊕ ν ⊕ ν → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun c => (∑ m, Gaft m *ᵥ (fun i => c (.inl (m,i)))) +
        R *ᵥ ((fun i => c (.inr (.inl i))) - (fun i => c (.inr (.inr i))))
      map_add' := by
        intro x y
        simp only [Pi.add_apply, ← Pi.add_def, add_sub_add_comm, mulVec_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, ← Pi.smul_def, ← smul_sub, mulVec_smul,
          ← Finset.smul_sum, RingHom.id_apply, smul_add] }
  let B := fun r : μ → ι → ℝ => -(∑ m, Gdip m *ᵥ r m)
  have hB : Continuous B := by
    unfold B
    simp_rw [← mulVecLin_apply]
    exact (continuous_finsetSum _ fun m _ =>
      (Gdip m).mulVecLin.continuous_of_finiteDimensional.comp (continuous_apply m)).neg
  let D := {r : μ → ι → ℝ | (∀ m, 0 ≤ r m) ∧ ∀ i, ∑ m, r m i ≤ cap}
  suffices he : anull Gaft Gdip R cap = A '' Set.Ici 0 + B '' D by
    rw [he]
    exact (orthant_image_closed A).add_right_of_isCompact ((compact_relocking cap).image hB)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,r,θ,hx,hr,hc,rfl⟩
    let c : (μ × α) ⊕ ν ⊕ ν → ℝ := Sum.elim (fun p => x p.1 p.2)
      (Sum.elim (fun i => max (θ i) 0) (fun i => max (-θ i) 0))
    have hn : 0 ≤ c := by
      rintro (⟨m,i⟩|i|i)
      · exact hx m i
      · exact le_max_right _ _
      · exact le_max_right _ _
    have he : ((fun i => max (θ i) 0) - fun i => max (-θ i) 0) = θ := by
      ext i
      simp only [Pi.sub_apply]
      rcases le_total (θ i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    refine ⟨_,⟨c,hn,rfl⟩,_,⟨r,⟨hr,hc⟩,rfl⟩,?_⟩
    simp only [A, B, c, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, he]
    abel
  · rintro _ ⟨_,⟨c,hn,rfl⟩,_,⟨r,⟨hr,hc⟩,rfl⟩,rfl⟩
    refine ⟨fun m i => c (.inl (m,i)),r,
      (fun i => c (.inr (.inl i))) - (fun i => c (.inr (.inr i))),
      fun m i => hn (.inl (m,i)),hr,hc,?_⟩
    simp only [A,B,LinearMap.coe_mk,AddHom.coe_mk]
    abel

open WithLp

theorem closest_model [Fintype κ] [DecidableEq κ] (N : Set (κ → ℝ))
    (hclosed : IsClosed N) (hconvex : Convex ℝ N) (hn : N.Nonempty)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (u : κ → ℝ) :
    ∃ y ∈ N, farkasDist L N u = eNorm (L⁻¹ *ᵥ (u - y)) ∧
      ∀ v ∈ N, (L⁻¹ *ᵥ (u - y)) ⬝ᵥ (L⁻¹ *ᵥ (v - y)) ≤ 0 := by
  let W := (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap.comp L⁻¹.mulVecLin
  have hinj : Function.Injective W := by
    intro x y h
    have he : L⁻¹ *ᵥ x = L⁻¹ *ᵥ y := congrArg ofLp h
    have he' := congrArg (fun z => L *ᵥ z) he
    simpa [mulVec_mulVec, mul_nonsing_inv _ hL] using he'
  have hcl := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isClosedMap
    N hclosed
  obtain ⟨_,⟨y,hy,rfl⟩,hm⟩ := exists_norm_eq_iInf_of_complete_convex (hn.image W)
    hcl.isComplete (hconvex.linear_image W) (W u)
  have hopt := (norm_eq_iInf_iff_real_inner_le_zero (hconvex.linear_image W)
    (Set.mem_image_of_mem W hy)).mp hm
  have hd (z : κ → ℝ) : ‖W u - W z‖ = eNorm (L⁻¹ *ᵥ (u - z)) := by
    rw [← map_sub, eNorm_eq]
    rfl
  refine ⟨y,hy,?_,fun v hv => ?_⟩
  · let f := fun z => eNorm (L⁻¹ *ᵥ (u - z))
    have hb : BddBelow (f '' N) := by
      refine ⟨0, ?_⟩; rintro _ ⟨_,_,rfl⟩; exact Real.sqrt_nonneg _
    apply le_antisymm (csInf_le hb (Set.mem_image_of_mem f hy))
    apply le_csInf (hn.image f)
    rintro _ ⟨z,hz,rfl⟩
    change eNorm (L⁻¹ *ᵥ (u - y)) ≤ eNorm (L⁻¹ *ᵥ (u - z))
    rw [← hd, ← hd, hm]
    exact ciInf_le (f := fun z : W '' N => ‖W u - z.val‖)
      ⟨0, by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ ⟨W z,Set.mem_image_of_mem W hz⟩
  · have h := hopt _ (Set.mem_image_of_mem W hv)
    rw [← map_sub, ← map_sub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at h
    exact h

theorem thm3_attained_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ) :
    ∃ u ∈ anull Gaft Gdip R cap, farkasDist L (anull Gaft Gdip R cap) uobs = eNorm (L⁻¹ *ᵥ (uobs - u)) := by
  obtain ⟨hc,hv⟩ := thm3_anull_closed_convex_proof Gaft Gdip R cap
  obtain ⟨y,hy,he,_⟩ := closest_model _ hc hv ⟨0,null_zero _ _ _ hcap⟩ L hL uobs
  exact ⟨y,hy,he⟩

/-- Theorem 3 (1): with one geometry the relocking is absorbed by the afterslip cone, and the distance
to the null set is the minimum of the projected misfit to the shifted observations. -/
theorem thm3_1_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α]
    (Gaft : Matrix κ α ℝ) (Gdip : Matrix κ ι ℝ) (R : Matrix κ ν ℝ) (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (P : Matrix κ κ ℝ) (hP : IsPerpProj P (L⁻¹ * R)) (Vpl dt : ℝ)
    (hV : 0 < Vpl) (hdt : 0 < dt)
    (hcone : ∀ y : ι → ℝ, 0 ≤ y → ∃ x : α → ℝ, 0 ≤ x ∧ Gdip *ᵥ y = Gaft *ᵥ x) (uobs : κ → ℝ) :
    IsLeast ((fun x' => eNorm (P *ᵥ (L⁻¹ *ᵥ (uobs + Gdip *ᵥ (fun _ => Vpl * dt) - Gaft *ᵥ x')))) ''
        {x' | 0 ≤ x'})
      (farkasDist L (anull (fun _ : Unit => Gaft) (fun _ : Unit => Gdip) R (Vpl * dt)) uobs) := by
  let c := fun _ : ι => Vpl * dt
  let D := fun x => L⁻¹ *ᵥ (uobs + Gdip *ᵥ c - Gaft *ᵥ x)
  let N := anull (fun _ : Unit => Gaft) (fun _ : Unit => Gdip) R (Vpl * dt)
  have hlow : ∀ x : α → ℝ, 0 ≤ x → farkasDist L N uobs ≤ eNorm (P *ᵥ D x) := by
    intro x hx
    have hp : P *ᵥ (D x - P *ᵥ D x) = 0 := by
      rw [mulVec_sub, mulVec_mulVec (D x) P P, hP.2.1, sub_self]
    obtain ⟨θ, hθ⟩ := (hP.2.2 _).mp hp
    have hm : Gaft *ᵥ x - Gdip *ᵥ c + R *ᵥ θ ∈ N :=
      ⟨fun _ => x, fun _ => c, θ, fun _ => hx, fun _ _ => (mul_pos hV hdt).le,
        by simp [c], by simp⟩
    refine (csInf_le ?_ (Set.mem_image_of_mem _ hm)).trans ?_
    · refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _
    · have he : uobs - (Gaft *ᵥ x - Gdip *ᵥ c + R *ᵥ θ) =
          uobs + Gdip *ᵥ c - Gaft *ᵥ x - R *ᵥ θ := by abel
      rw [he, mulVec_sub, mulVec_mulVec θ L⁻¹ R, ← hθ]
      change eNorm (D x - (D x - P *ᵥ D x)) ≤ eNorm (P *ᵥ D x)
      rw [sub_sub_cancel]
  refine ⟨?_, by rintro _ ⟨x, hx, rfl⟩; exact hlow x hx⟩
  obtain ⟨_, ⟨x, r, θ, hx, hr, hc, rfl⟩, hu⟩ := thm3_attained_proof (fun _ : Unit => Gaft)
    (fun _ : Unit => Gdip) R L hL (Vpl * dt) (mul_pos hV hdt).le uobs
  have hr' : 0 ≤ c - r () := sub_nonneg.mpr fun i => by simpa [c] using hc i
  obtain ⟨z, hz, he⟩ := hcone _ hr'
  have hx' : 0 ≤ x () + z := add_nonneg (hx ()) hz
  refine ⟨x () + z, hx', le_antisymm ?_ (hlow _ hx')⟩
  rw [hu]
  simp only [Fintype.sum_unique]
  have heq : uobs + Gdip *ᵥ c - Gaft *ᵥ (x () + z) =
      uobs - (Gaft *ᵥ x () - Gdip *ᵥ r () + R *ᵥ θ) + R *ᵥ θ := by
    rw [mulVec_add, ← he, mulVec_sub]
    abel
  have hz' := (hP.2.2 ((L⁻¹ * R) *ᵥ θ)).mpr ⟨θ, rfl⟩
  change eNorm (P *ᵥ (L⁻¹ *ᵥ (uobs + Gdip *ᵥ c - Gaft *ᵥ (x () + z)))) ≤ _
  rw [heq, mulVec_add, mulVec_mulVec θ L⁻¹ R, mulVec_add, hz', add_zero]
  exact proj_contract hP _

end MegathrustSlipGauge
