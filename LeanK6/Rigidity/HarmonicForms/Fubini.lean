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

public import LeanK6.Rigidity.HarmonicForms.Immersed
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false

/-! §4.1. Finitely many maps to the Riemann sphere induce a metric
by pullback of the standard projective metric. In a normal chart
the induced metric is the identity up to second order. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic
open Topology Filter Module Set Metric
open scoped ContDiff ComplexConjugate Classical
open Line

section Adjoint
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  [CompleteSpace M]

variable (E M) in
/-- The adjoint as a real linear map. -/
def star₀ : (E →L[ℂ] M) →L[ℝ] (M →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun r A => by
        change ContinuousLinearMap.adjoint (r • A) = r • ContinuousLinearMap.adjoint A
        rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul] } 1 fun A => by
    rw [one_mul]
    exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).le

theorem star₀_apply (A : E →L[ℂ] M) : star₀ E M A = ContinuousLinearMap.adjoint A := rfl

/-- The metric induced by a linear map. -/
def gram (A : E →L[ℂ] M) : E →L[ℂ] E := (star₀ E M A).comp A

theorem gram_inner (A : E →L[ℂ] M) (v w : E) : inner ℂ (gram A v) w = inner ℂ (A v) (A w) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem inner_gram (A : E →L[ℂ] M) (v w : E) : inner ℂ v (gram A w) = inner ℂ (A v) (A w) :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem gram_smooth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : W → E →L[ℂ] M}
    {U : Set W} (h : ContDiffOn ℝ ∞ T U) : ContDiffOn ℝ ∞ (fun z => gram (T z)) U := by
  have b : ContDiff ℝ ∞ fun p : (M →L[ℂ] E) × (E →L[ℂ] M) => p.1.comp p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℂ)).contDiff.restrict_scalars ℝ
  exact b.comp_contDiffOn (((star₀ E M).contDiff.comp_contDiffOn h).prodMk h)

/-- The first derivative of the induced metric. -/
theorem gram_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : W → E →L[ℂ] M}
    {z : W} {T' : W →L[ℝ] (E →L[ℂ] M)} (h : HasFDerivAt T T' z)
    (flat : ∀ v, (star₀ E M (T z)).comp (T' v) = 0) :
    HasFDerivAt (fun z => gram (T z)) (0 : W →L[ℝ] (E →L[ℂ] E)) z := by
  have b := ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := E) (F := M) (G := E)).hasFDerivAt
    (star₀ E M (T z),T z)).restrictScalars ℝ
  have d := b.comp z (((star₀ E M).hasFDerivAt.comp z h).prodMk h)
  refine d.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change (star₀ E M (T z)).comp (T' v)+(star₀ E M (T' v)).comp (T z) = 0
  have k : (star₀ E M (T' v)).comp (T z) = ContinuousLinearMap.adjoint ((star₀ E M (T z)).comp (T' v)) := by
    rw [ContinuousLinearMap.adjoint_comp,star₀_apply,star₀_apply,ContinuousLinearMap.adjoint_adjoint]
  rw [k,flat,map_zero,add_zero]

/-- An injective endomorphism is invertible. -/
theorem unit_of {A : E →L[ℂ] E} (h : ∀ v, A v = 0 → v = 0) : IsUnit A := by
  have inj : Function.Injective A.toLinearMap := (injective_iff_map_eq_zero A).mpr h
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  refine ⟨⟨A,(e.symm : E →L[ℂ] E),ContinuousLinearMap.ext fun v => ?_,ContinuousLinearMap.ext fun v => ?_⟩,rfl⟩
  · exact e.apply_symm_apply v
  · exact e.symm_apply_apply v

theorem gram_unit {A : E →L[ℂ] M} (h : ∀ v, A v = 0 → v = 0) : IsUnit (gram A) :=
  unit_of fun v hv => h v (inner_self_eq_zero (𝕜 := ℂ).mp (by
    rw [← gram_inner,hv,inner_zero_left]))

/-- The inverse of the metric in the image of a linear map. -/
theorem gram_inverse {A : E →L[ℂ] M} {B : E →L[ℂ] M} {D : E →L[ℂ] E}
    (hA : ∀ v, A v = 0 → v = 0) (hB : ∀ v, B v = 0 → v = 0)
    (e : ∀ v w, inner ℂ (B v) (B w) = inner ℂ (A (D v)) (A (D w))) :
    Ring.inverse (gram A) = D.comp ((Ring.inverse (gram B)).comp (ContinuousLinearMap.adjoint D)) := by
  have uA := gram_unit hA
  have uB := gram_unit hB
  have rel : ∀ v, ContinuousLinearMap.adjoint D (gram A (D v)) = gram B v := fun v =>
    ext_inner_right ℂ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left,gram_inner,gram_inner,e]
  have uD : IsUnit D := unit_of fun v hv => hB v (inner_self_eq_zero (𝕜 := ℂ).mp (by
    rw [e,hv,map_zero,inner_zero_left]))
  have iB : ∀ v, Ring.inverse (gram B) (gram B v) = v := fun v =>
    congrArg (fun C : E →L[ℂ] E => C v) (Ring.inverse_mul_cancel _ uB)
  have key : (D.comp ((Ring.inverse (gram B)).comp (ContinuousLinearMap.adjoint D)))*gram A = 1 := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v,rfl⟩ : ∃ v, D v = w := ⟨Ring.inverse D w,
      congrArg (fun C : E →L[ℂ] E => C w) (Ring.mul_inverse_cancel _ uD)⟩
    change D (Ring.inverse (gram B) (ContinuousLinearMap.adjoint D (gram A (D v)))) = D v
    rw [rel,iB]
  calc Ring.inverse (gram A) = 1*Ring.inverse (gram A) := (one_mul _).symm
    _ = _ := by rw [← key,mul_assoc,Ring.mul_inverse_cancel _ uA,mul_one]
end Adjoint

namespace Immersed
variable {X : Type} [TopologicalSpace X] (S : Immersed X)

/-- A component of the affine coordinates. -/
def pick (i : S.I) : S.M →L[ℂ] S.M :=
  (EuclideanSpace.proj i : S.M →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))

theorem pick_apply (i j : S.I) (w : S.M) : (S.pick i w) j = if j = i then w i else 0 := by
  change (w i • (EuclideanSpace.single i (1 : ℂ) : S.M)) j = _
  rw [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem pick_sum (w : S.M) : ∑ i, S.pick i w = w := by
  ext j
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_congr rfl fun i _ => S.pick_apply i j w,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ j)]

variable (N : ∀ p, S.Normal p) (p : X)

/-- The normal chart at a point. -/
def c (z : S.E) : X := (N p).ε.symm z

/-- The affine coordinates in the normal chart. -/
def J (z : S.E) : S.M := S.near p (S.c N p z)

/-- The factor of the metric. -/
def factor (i : S.I) (z : S.E) : ℝ := (1+‖S.J N p z i‖^2)⁻¹

/-- The differential of the affine coordinates normalized by the
factors of the projective metrics. -/
def T (z : S.E) : S.E →L[ℂ] S.M :=
  ∑ i, S.factor N p i z • (S.pick i).comp (fderiv ℂ (S.J N p) z)

variable {N p}

theorem centre : S.c N p 0 = p := by
  rw [c,← (N p).zero]; exact (N p).ε.left_inv (N p).src

theorem mem_zero : (0 : S.E) ∈ ball (0 : S.E) (N p).r := mem_ball_self (N p).pos

theorem J_zero : S.J N p 0 = 0 := by rw [J,centre,near_self]

section Ball
variable {z : S.E} (hz : z ∈ ball (0 : S.E) (N p).r)
include hz

theorem J_smooth : ContDiffAt ℂ ω (S.J N p) z := S.near_smooth ((N p).holo z hz) ((N p).off z hz)

theorem T_apply (v : S.E) (i : S.I) : (S.T N p z v) i =
    speed (lft (S.y i p)) (fun z => S.y i (S.c N p z)) z v := by
  have e : (S.T N p z v) i = ∑ j, (S.factor N p j z : ℂ)*(S.pick j (fderiv ℂ (S.J N p) z v)) i := by
    have : S.T N p z v = ∑ j, S.factor N p j z • S.pick j (fderiv ℂ (S.J N p) z v) := by
      rw [T,_root_.sum_apply]; rfl
    rw [this,WithLp.ofLp_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => rfl
  rw [e,Finset.sum_congr rfl fun j _ => by rw [S.pick_apply j i,mul_ite,mul_zero],Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ i),speed_apply]
  have d := S.near_deriv ((N p).holo z hz) ((N p).off z hz) v i
  change (S.factor N p i z : ℂ)*(fderiv ℂ (fun z => S.near p ((N p).ε.symm z)) z v) i = _
  rw [d,factor]
  push_cast
  rfl

/-- The coordinates of the chart are recovered by the projection. -/
theorem proj_deriv : (star₀ S.E S.M (N p).ι.toContinuousLinearMap).comp (fderiv ℂ (S.J N p) z) = 1 := by
  have d := ((S.J_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have k := (star₀ S.E S.M (N p).ι.toContinuousLinearMap).hasFDerivAt.comp z d
  refine (k.congr_of_eventuallyEq (f₁ := id) ?_).unique (hasFDerivAt_id z)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  change w = star₀ S.E S.M (N p).ι.toContinuousLinearMap (S.J N p w)
  rw [star₀_apply]
  exact ((N p).eq w hw).symm

theorem T_injective (v : S.E) (h : S.T N p z v = 0) : v = 0 := by
  have k : fderiv ℂ (S.J N p) z v = 0 := by
    ext i
    have a : (S.T N p z v) i = 0 := by rw [h]; rfl
    rw [S.T_apply hz,speed_apply] at a
    have d := S.near_deriv ((N p).holo z hz) ((N p).off z hz) v i
    refine d.trans ((mul_eq_zero.mp a).resolve_left (inv_ne_zero ?_))
    have : (0 : ℝ) < 1+‖chi (lft (S.y i p)) (S.y i (S.c N p z))‖^2 := by positivity
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have l := congrArg (fun A : S.E →L[ℂ] S.E => A v) (S.proj_deriv hz)
  change star₀ S.E S.M _ (fderiv ℂ (S.J N p) z v) = v at l
  rw [← l,k,map_zero]
end Ball

theorem T_smooth : ContDiffOn ℝ ∞ (S.T N p) (ball 0 (N p).r) := fun z hz => by
  have sJ := S.J_smooth hz
  have dJ : ContDiffAt ℂ ω (fderiv ℂ (S.J N p)) z := sJ.fderiv_right (m := ω) (by simp)
  have h : ContDiffAt ℝ ∞ (S.T N p) z := by
    refine ContDiffAt.sum fun i _ => ?_
    have hJ : ContDiffAt ℝ ∞ (fun z => S.J N p z i) z :=
      (((EuclideanSpace.proj i : S.M →L[ℂ] ℂ).contDiff.contDiffAt.comp z sJ).restrict_scalars ℝ).of_le
        (by simp)
    refine ContDiffAt.smul (((contDiffAt_const.add (hJ.norm_sq ℝ))).inv (by positivity)) ?_
    exact (((ContinuousLinearMap.compL ℂ S.E S.M S.M (S.pick i)).contDiff.contDiffAt.comp z
      dJ).restrict_scalars ℝ).of_le (by simp)
  exact h.contDiffWithinAt

theorem T_zero : S.T N p 0 = (N p).ι.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [T,_root_.sum_apply]
  have f (i : S.I) : S.factor N p i 0 = 1 := by rw [factor,J_zero]; simp
  have : fderiv ℂ (S.J N p) 0 = (N p).ι.toContinuousLinearMap := (N p).deriv
  rw [Finset.sum_congr rfl fun i _ => by rw [f,one_smul,this]]
  exact S.pick_sum _

theorem T_deriv : ∃ T' : S.E →L[ℝ] (S.E →L[ℂ] S.M), HasFDerivAt (S.T N p) T' 0 ∧
    ∀ v, (star₀ S.E S.M (S.T N p 0)).comp (T' v) = 0 := by
  have sJ := S.J_smooth (N := N) (p := p) S.mem_zero
  have dJ : ContDiffAt ℂ ω (fderiv ℂ (S.J N p)) 0 := sJ.fderiv_right (m := ω) (by simp)
  have d := (dJ.differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℂ (fderiv ℂ (S.J N p)) 0
  have f (i : S.I) : HasFDerivAt (S.factor N p i) (0 : S.E →L[ℝ] ℝ) 0 := by
    have h₁ : HasFDerivAt (fun z => S.J N p z i) ((((EuclideanSpace.proj i : S.M →L[ℂ] ℂ).comp
        (fderiv ℂ (S.J N p) 0))).restrictScalars ℝ) 0 :=
      ((EuclideanSpace.proj i : S.M →L[ℂ] ℂ).hasFDerivAt.comp 0
        (sJ.differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ
    have h₂ := (hasDerivAt_inv (x := 1+‖S.J N p 0 i‖^2) (by positivity)).comp_hasFDerivAt 0
      (h₁.norm_sq.const_add 1)
    refine h₂.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have z0 : S.J N p 0 i = 0 := by rw [J_zero]; rfl
    simp [z0]
  have t : HasFDerivAt (S.T N p) (∑ i, (S.factor N p i 0 •
      ((ContinuousLinearMap.compL ℂ S.E S.M S.M (S.pick i)).comp L).restrictScalars ℝ+
        (0 : S.E →L[ℝ] ℝ).smulRight ((S.pick i).comp (fderiv ℂ (S.J N p) 0)))) 0 :=
    HasFDerivAt.fun_sum fun i _ => (f i).smul
      (((ContinuousLinearMap.compL ℂ S.E S.M S.M (S.pick i)).hasFDerivAt.comp 0 d).restrictScalars ℝ)
  refine ⟨_,t,fun v => ?_⟩
  have e : (∑ i, (S.factor N p i 0 •
      ((ContinuousLinearMap.compL ℂ S.E S.M S.M (S.pick i)).comp L).restrictScalars ℝ+
        (0 : S.E →L[ℝ] ℝ).smulRight ((S.pick i).comp (fderiv ℂ (S.J N p) 0)))) v = L v := by
    refine ContinuousLinearMap.ext fun w => ?_
    have f0 (i : S.I) : S.factor N p i 0 = 1 := by rw [factor,J_zero]; simp
    rw [_root_.sum_apply,_root_.sum_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (S.pick_sum (L v w))
    rw [f0]
    change (1 : ℝ) • S.pick i (L v w)+(0 : ℝ) • S.pick i (fderiv ℂ (S.J N p) 0 w) = _
    rw [one_smul,zero_smul,add_zero]
  rw [e,T_zero]
  -- the projection of the differential is constant
  have k := (ContinuousLinearMap.compL ℂ S.E S.M S.E
    (star₀ S.E S.M (N p).ι.toContinuousLinearMap)).hasFDerivAt.comp 0 d
  have k' : HasFDerivAt (fun z => (star₀ S.E S.M (N p).ι.toContinuousLinearMap).comp
      (fderiv ℂ (S.J N p) z)) (0 : S.E →L[ℂ] (S.E →L[ℂ] S.E)) 0 := by
    refine (hasFDerivAt_const (1 : S.E →L[ℂ] S.E) (0 : S.E)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds S.mem_zero] with w hw using S.proj_deriv hw
  exact congrArg (fun A : S.E →L[ℂ] (S.E →L[ℂ] S.E) => A v) (k.unique k')
end Immersed

end LeanK6.PeriodMaps.Harmonic
end
