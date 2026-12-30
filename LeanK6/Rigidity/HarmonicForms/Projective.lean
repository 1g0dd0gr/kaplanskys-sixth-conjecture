/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.HarmonicForms.Fubini
public import LeanK6.Rigidity.HarmonicForms.Pullback

@[expose] public section

set_option autoImplicit false

/-! §4.1. The Kähler structure defined by an immersion into a product of
Riemann spheres, for a proper cocompact action which permutes the
components up to rotations. A continuous map to such a space is
holomorphic as soon as its components are. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Immersed
open Topology Filter Module Set Metric
open scoped ContDiff ComplexConjugate Classical
open Line

variable {X : Type} [TopologicalSpace X] (S : Immersed X)

/-- A normal chart at every point. -/
def normal (p : X) : S.Normal p := (S.exists_normal p).some

/-- The inverse of the metric in the normal charts. -/
def a (p : X) (z : S.E) : S.E →L[ℂ] S.E := Ring.inverse (gram (S.T S.normal p z))

variable {S}

theorem gram_unit' {p : X} {z : S.E} (hz : z ∈ ball (0 : S.E) (S.normal p).r) :
    IsUnit (gram (S.T S.normal p z)) := gram_unit (S.T_injective hz)

theorem gram_zero (p : X) : gram (S.T S.normal p 0) = 1 := by
  rw [S.T_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  change star₀ S.E S.M _ ((S.normal p).ι v) = v
  rw [star₀_apply]; exact adjoint_isometry _ v

theorem a_smooth (p : X) : ContDiffOn ℝ ∞ (S.a p) (ball 0 (S.normal p).r) := fun z hz => by
  obtain ⟨u,hu⟩ := gram_unit' hz
  have h₁ : ContDiffAt ℝ ∞ (Ring.inverse : (S.E →L[ℂ] S.E) → _) (gram (S.T S.normal p z)) := by
    rw [← hu]; exact (contDiffAt_ringInverse ℂ u).restrict_scalars ℝ
  exact (h₁.comp z ((gram_smooth S.T_smooth).contDiffAt (isOpen_ball.mem_nhds hz))).contDiffWithinAt

theorem a_flat (p : X) : fderiv ℝ (S.a p) 0 = 0 := by
  obtain ⟨T',h,flat⟩ := S.T_deriv (N := S.normal) (p := p)
  have d := gram_deriv h flat
  have h₁ : HasFDerivAt (Ring.inverse : (S.E →L[ℂ] S.E) → _)
      ((fderiv ℂ Ring.inverse (1 : S.E →L[ℂ] S.E)).restrictScalars ℝ) (gram (S.T S.normal p 0)) := by
    rw [gram_zero]
    exact ((hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : (S.E →L[ℂ] S.E)ˣ)).differentiableAt).hasFDerivAt.restrictScalars ℝ
  exact ((h₁.comp 0 d).congr_fderiv (ContinuousLinearMap.comp_zero _)).fderiv

/-- The metric is symmetric, and so is its inverse. -/
theorem a_symm {p : X} {z : S.E} (hz : z ∈ ball (0 : S.E) (S.normal p).r) (v w : S.E) :
    inner ℂ (S.a p z v) w = inner ℂ v (S.a p z w) := by
  have r : ∀ v, gram (S.T S.normal p z) (S.a p z v) = v := fun v =>
    congrArg (fun C : S.E →L[ℂ] S.E => C v) (Ring.mul_inverse_cancel _ (gram_unit' hz))
  calc inner ℂ (S.a p z v) w = inner ℂ (S.a p z v) (gram (S.T S.normal p z) (S.a p z w)) := by rw [r]
    _ = inner ℂ (gram (S.T S.normal p z) (S.a p z v)) (S.a p z w) := by rw [inner_gram,gram_inner]
    _ = _ := by rw [r]

theorem a_pos {p : X} {z : S.E} (hz : z ∈ ball (0 : S.E) (S.normal p).r) (v : S.E) (hv : v ≠ 0) :
    0 < (inner ℂ (S.a p z v) v).re := by
  have r : ∀ v, gram (S.T S.normal p z) (S.a p z v) = v := fun v =>
    congrArg (fun C : S.E →L[ℂ] S.E => C v) (Ring.mul_inverse_cancel _ (gram_unit' hz))
  have ne : S.T S.normal p z (S.a p z v) ≠ 0 := fun h => hv (by
    rw [← r v,S.T_injective hz _ h,map_zero])
  have e : inner ℂ (S.a p z v) v = inner ℂ (S.T S.normal p z (S.a p z v))
      (S.T S.normal p z (S.a p z v)) := by
    conv_lhs => rw [← r v,r]
    rw [← inner_gram,r]
  rw [e,inner_self_eq_norm_sq_to_K]
  have : (0 : ℝ) < ‖S.T S.normal p z (S.a p z v)‖^2 := by positivity
  exact_mod_cast this

section Action
variable {Γ : Type} [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]

variable (S Γ) in
/-- The group permutes the maps to the Riemann sphere up to rotations. -/
def Moves : Prop := ∀ g : Γ, ∃ (σ : Equiv.Perm S.I) (u : S.I → ℂˣ), (∀ i, ‖(u i : ℂ)‖ = 1) ∧
  ∀ i x, S.y i (g • x) = Spheres.scale (u i) (S.y (σ i) x)

variable (move : S.Moves Γ)
include move

/-- The normal charts are related by holomorphic isometries. -/
theorem change (p q : X) (g : Γ) (x : S.E) (hx : x ∈ ball (0 : S.E) (S.normal p).r)
    (y : S.E) (hy : y ∈ ball (0 : S.E) (S.normal q).r)
    (h : S.c S.normal q y = g • S.c S.normal p x) :
    ∃ (φ : S.E → S.E) (N : Set S.E), IsOpen N ∧ y ∈ N ∧ N ⊆ ball 0 (S.normal q).r ∧ φ y = x ∧
      ContDiffOn ℂ ∞ φ N ∧ MapsTo φ N (ball 0 (S.normal p).r) ∧
        (∀ z ∈ N, S.c S.normal q z = g • S.c S.normal p (φ z)) ∧
          ∀ z ∈ N, S.a p (φ z) = (fderiv ℂ φ z).comp
            ((S.a q z).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z))) := by
  obtain ⟨σ,u,hu,mv⟩ := move g⁻¹
  let π := ContinuousLinearMap.adjoint (S.normal p).ι.toContinuousLinearMap
  let f : S.E → X := fun z => g⁻¹ • S.c S.normal q z
  let φ : S.E → S.E := fun z => π (S.near p (f z))
  let O : Set X := (S.normal p).ε.symm '' ball 0 (S.normal p).r
  have oO : IsOpen O := (S.normal p).ε.isOpen_image_symm_of_subset_target isOpen_ball (S.normal p).sub
  let N : Set S.E := ball 0 (S.normal q).r ∩ f ⁻¹' O
  have cf : ContinuousOn f (ball 0 (S.normal q).r) := (continuous_const_smul g⁻¹).comp_continuousOn
    ((S.normal q).ε.continuousOn_symm.mono (S.normal q).sub)
  have oN : IsOpen N := cf.isOpen_inter_preimage isOpen_ball oO
  have back : ∀ z ∈ N, φ z ∈ ball (0 : S.E) (S.normal p).r ∧ S.c S.normal p (φ z) = f z := by
    rintro z ⟨-,w,hw,e⟩
    have k : φ z = w := by
      change π (S.near p (f z)) = w
      rw [← e]; exact (S.normal p).eq w hw
    rw [k]; exact ⟨hw,e⟩
  have fy : f y = S.c S.normal p x := by
    change g⁻¹ • S.c S.normal q y = _
    rw [h,inv_smul_smul]
  have yN : y ∈ N := ⟨hy,x,hx,fy.symm⟩
  have hf : ∀ z ∈ N, ∀ i, Holo (fun z => S.y i (f z)) z := fun z hz i => by
    refine (((S.normal q).holo z hz.1 (σ i)).scale (u i)).congr (Eventually.of_forall fun z => ?_)
    exact mv i _
  have of : ∀ z ∈ N, ∀ i, her (lft (S.y i p)) (lft (S.y i (f z))) ≠ 0 := fun z hz i => by
    rw [← (back z hz).2]; exact (S.normal p).off _ (back z hz).1 i
  have sφ : ∀ z ∈ N, ContDiffAt ℂ ω φ z := fun z hz =>
    π.contDiff.contDiffAt.comp z (S.near_smooth (hf z hz) (of z hz))
  refine ⟨φ,N,oN,yN,inter_subset_left,?_,fun z hz => ((sφ z hz).of_le (by simp)).contDiffWithinAt,
    fun z hz => (back z hz).1,fun z hz => ?_,fun z hz => ?_⟩
  · change π (S.near p (f y)) = x
    rw [fy]; exact (S.normal p).eq x hx
  · rw [(back z hz).2]; exact (smul_inv_smul g _).symm
  · refine gram_inverse (S.T_injective (back z hz).1) (S.T_injective hz.1) fun v w => ?_
    have dφ := (sφ z hz).differentiableAt (by simp)
    have key (i : S.I) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ v, (S.T S.normal p (φ z) (fderiv ℂ φ z v)) i =
        θ*(S.T S.normal q z v) (σ i) := by
      have ev : (fun z => S.y i (S.c S.normal p (φ z))) =ᶠ[𝓝 z]
          fun z => Spheres.scale (u i) (S.y (σ i) (S.c S.normal q z)) := by
        filter_upwards [oN.mem_nhds hz] with z' hz'
        rw [(back z' hz').2]; exact mv i _
      have o := (S.normal p).off _ (back z hz).1 i
      obtain ⟨θ,hθ,e⟩ := speed_change ((S.normal q).holo z hz.1 (σ i)) (hu i) ev
        ((S.normal q).off z hz.1 (σ i)) o
      refine ⟨θ,hθ,fun v => ?_⟩
      rw [S.T_apply (back z hz).1,S.T_apply hz.1]
      exact (speed_comp ((S.normal p).holo _ (back z hz).1 i) dφ o v).symm.trans (e v)
    choose θ hθ e using key
    rw [PiLp.inner_apply,PiLp.inner_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp σ fun i =>
      inner ℂ ((S.T S.normal q z v) i) ((S.T S.normal q z w) i)) |>.symm
    rw [e,e,RCLike.inner_apply,RCLike.inner_apply,map_mul]
    have one : θ i*conj (θ i) = 1 := by
      rw [Complex.mul_conj',hθ]; norm_num
    linear_combination ((S.T S.normal q z w) (σ i)*conj ((S.T S.normal q z v) (σ i)))*one

variable [T2Space X] [PreconnectedSpace X]
  (proper : ∀ K : Set X, IsCompact K → {g : Γ | ∃ p ∈ K, g • p ∈ K}.Finite)
  (compact : ∃ K : Set X, IsCompact K ∧ ∀ p, ∃ g : Γ, g • p ∈ K)
include proper compact

/-- The Kähler structure. -/
def kahler : Elliptic.ClosedHermitianForm Γ X where
  E := S.E
  c := S.c S.normal
  r := fun p => (S.normal p).r
  a := S.a
  pos := fun p => (S.normal p).pos
  centre := fun _ => S.centre
  chart := fun p => Elliptic.Rotations.trivial ℂ ((S.normal p).ε.symm.injOn.mono (S.normal p).sub)
  cont := fun p => (S.normal p).ε.continuousOn_symm.mono (S.normal p).sub
  image := fun p U hU oU =>
    (S.normal p).ε.isOpen_image_symm_of_subset_target oU (hU.trans (S.normal p).sub)
  smooth := a_smooth
  symm := fun _ _ hx => a_symm hx
  posdef := fun _ _ hx => a_pos hx
  one := fun p => by rw [a,gram_zero,Ring.inverse_one]
  flat := a_flat
  change := change move
  proper := proper
  compact := compact

/-- A continuous map with holomorphic components is holomorphic. -/
theorem hol_of {Γ' X' : Type} [Group Γ'] [MulAction Γ' X'] (K : Elliptic.ClosedHermitianForm Γ' X') {f : X' → X}
    (cf : letI := K.top; Continuous f)
    (h : ∀ p i, Holo (fun z => S.y i (f (K.c p z))) 0) :
    Elliptic.ClosedHermitianForm.Hol K (S.kahler move proper compact) f := fun p => by
  let _ := K.top
  let π := ContinuousLinearMap.adjoint (S.normal (f p)).ι.toContinuousLinearMap
  have o : ∀ i, her (lft (S.y i (f p))) (lft (S.y i (f (K.c p 0)))) ≠ 0 := fun i => by
    rw [K.centre]; exact her_lft _
  refine ⟨fun z => π (S.near (f p) (f (K.c p z))),
    (π.contDiff.contDiffAt.comp 0 (S.near_smooth (h p) o)).of_le (by simp),?_,?_⟩
  · change π (S.near (f p) (f (K.c p 0))) = 0
    rw [K.centre,near_self,map_zero]
  · have c : ContinuousAt (fun z => f (K.c p z)) 0 := cf.continuousAt.comp
      ((K.cont p).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (K.pos p))))
    have oO : IsOpen ((S.normal (f p)).ε.symm '' ball 0 (S.normal (f p)).r) :=
      (S.normal (f p)).ε.isOpen_image_symm_of_subset_target isOpen_ball (S.normal (f p)).sub
    have m : f (K.c p 0) ∈ (S.normal (f p)).ε.symm '' ball 0 (S.normal (f p)).r := by
      rw [K.centre]; exact ⟨0,S.mem_zero,S.centre⟩
    filter_upwards [c.eventually (oO.mem_nhds m)] with z hz
    obtain ⟨w,hw,e⟩ := hz
    change f (K.c p z) = (S.normal (f p)).ε.symm (π (S.near (f p) (f (K.c p z))))
    rw [← e]
    exact congrArg _ ((S.normal (f p)).eq w hw).symm
end Action

end LeanK6.PeriodMaps.Harmonic.Immersed
end
