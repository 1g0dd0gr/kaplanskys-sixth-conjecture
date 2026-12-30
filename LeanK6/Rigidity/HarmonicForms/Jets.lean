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

public import LeanK6.Rigidity.HarmonicForms.Siu
public import LeanK6.Rigidity.HarmonicForms.Normal
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

set_option autoImplicit false

/-! §4.1. The logarithmic derivative of a metric in a chart, its
derivatives, and the behaviour of one-forms under holomorphic changes of
charts. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

theorem at_two {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : W → V} {U : Set W} (oU : IsOpen U) (h : ContDiffOn ℝ ∞ u U) {x : W}
    (hx : x ∈ U) : ContDiffAt ℝ 2 u x :=
  (h.contDiffAt (oU.mem_nhds hx)).of_le (by norm_num)

section Logarithmic
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

/-- The logarithmic derivative of a family of metrics. -/
def logd (h : W → Form J) (x : W) : W →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (op (inv (h x)))).comp ((op (J := J)).comp (fderiv ℝ h x))

theorem logd_apply (h : W → Form J) (x v : W) :
    logd h x v = op (inv (h x))*op (fderiv ℝ h x v) := rfl

variable {h : W → Form J} {U : Set W} (oU : IsOpen U) (sh : ContDiffOn ℝ ∞ h U)
  (ph : ∀ x ∈ U, h x ∈ Pos J)
include oU sh ph

theorem root_smooth : ContDiffOn ℝ ∞ (fun x => op (inv (h x))) U :=
  op_smooth.comp_contDiffOn (inv_smooth.comp sh fun x hx => ph x hx)

theorem logd_smooth : ContDiffOn ℝ ∞ (logd h) U := by
  refine contDiffOn_clm_apply.mpr fun v => ?_
  have h₁ : ContDiffOn ℝ ∞ (fun x => op (fderiv ℝ h x v)) U :=
    op_smooth.comp_contDiffOn ((sh.fderiv_of_isOpen oU (by simp)).clm_apply contDiffOn_const)
  exact (root_smooth oU sh ph).mul h₁

/-- The derivative of the inverse. -/
theorem root_deriv {x : W} (hx : x ∈ U) (v : W) :
    fderiv ℝ (fun x => op (inv (h x))) x v =
      -(op (inv (h x))*op (fderiv ℝ h x v)*op (inv (h x))) := by
  have d₁ : HasFDerivAt (fun x => op (inv (h x))) _ x :=
    (((root_smooth oU sh ph).contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fun x => op (h x)) ((op (J := J)).comp (fderiv ℝ h x)) x :=
    (op (J := J)).hasFDerivAt.comp x
      ((sh.contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have e : (fun x => op (inv (h x))*op (h x)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [oU.mem_nhds hx] with y hy
    exact ContinuousLinearMap.ext fun w => Pos.left (ph y hy) w
  have u := (d₁.mul' d₂).unique ((hasFDerivAt_const (1 : E →L[ℝ] E) x).congr_of_eventuallyEq e)
  have u' := congrArg (fun T : W →L[ℝ] (E →L[ℝ] E) => T v) u
  change op (inv (h x))*op (fderiv ℝ h x v)+fderiv ℝ (fun x => op (inv (h x))) x v*op (h x) = 0
    at u'
  have r : op (h x)*op (inv (h x)) = 1 := ContinuousLinearMap.ext fun w => Pos.right (ph x hx) w
  have := congrArg (fun T => T*op (inv (h x))) (eq_neg_of_add_eq_zero_right u')
  beta_reduce at this
  rw [mul_assoc,r,mul_one,neg_mul] at this
  exact this

/-- The derivative of the logarithmic derivative. -/
theorem logd_deriv {x : W} (hx : x ∈ U) (v w : W) : fderiv ℝ (logd h) x v w =
    op (inv (h x))*op (hess h x v w)-
      op (inv (h x))*op (fderiv ℝ h x v)*(op (inv (h x))*op (fderiv ℝ h x w)) := by
  have d₁ : HasFDerivAt (fun x => op (inv (h x))) _ x :=
    (((root_smooth oU sh ph).contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fun y => op (fderiv ℝ h y w))
      ((op (J := J)).comp ((ContinuousLinearMap.apply ℝ (Form J) w).comp (hess h x))) x :=
    (op (J := J)).hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ (Form J) w).hasFDerivAt.comp x
      (hess_deriv (at_two oU sh hx)))
  have d₃ : HasFDerivAt (fun y => logd h y w)
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w).comp (fderiv ℝ (logd h) x)) x :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w).hasFDerivAt.comp x
      (((logd_smooth oU sh ph).contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have u := congrArg (fun T : W →L[ℝ] (E →L[ℝ] E) => T v) (d₃.unique (d₁.mul' d₂))
  change fderiv ℝ (logd h) x v w = op (inv (h x))*op (hess h x v w)+
    fderiv ℝ (fun x => op (inv (h x))) x v*op (fderiv ℝ h x w) at u
  rw [u,root_deriv oU sh ph hx,neg_mul,mul_assoc (op (inv (h x))*op (fderiv ℝ h x v)),
    ← sub_eq_add_neg]

theorem logd_curl {x : W} (hx : x ∈ U) (v w : W) :
    fderiv ℝ (logd h) x v w-fderiv ℝ (logd h) x w v =
      logd h x w*logd h x v-logd h x v*logd h x w := by
  have s := hess_symm (at_two oU sh hx) v w
  rw [logd_deriv oU sh ph hx,logd_deriv oU sh ph hx,s,logd_apply,logd_apply]; abel
end Logarithmic

section Linear
variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A continuous bilinear map as a bilinear map. -/
def lin₂ (B : W →L[ℝ] W →L[ℝ] V) : W →ₗ[ℝ] W →ₗ[ℝ] V := LinearMap.mk₂ ℝ (fun v w => B v w)
  (fun x y w => by simp) (fun r x w => by simp) (fun w x y => by simp) (fun r w x => by simp)

/-- A continuous trilinear map as a trilinear map. -/
def lin₃ (B : W →L[ℝ] W →L[ℝ] W →L[ℝ] V) : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] V where
  toFun m := lin₂ (B m)
  map_add' x y := LinearMap.ext fun v => LinearMap.ext fun w => by
    change B (x+y) v w = B x v w+B y v w
    simp
  map_smul' r x := LinearMap.ext fun v => LinearMap.ext fun w => by
    change B (r • x) v w = r • B x v w
    simp
end Linear

section Jet
variable {W A : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- The derivatives of a one-form with values in an algebra. -/
def jetOf (F : W → W →L[ℝ] A) {U : Set W} (oU : IsOpen U) (sF : ContDiffOn ℝ ∞ F U)
    (curl : ∀ x ∈ U, ∀ v w, fderiv ℝ F x v w-fderiv ℝ F x w v = F x w*F x v-F x v*F x w)
    {x : W} (hx : x ∈ U) : Jet W A where
  P := (F x).toLinearMap
  D := lin₂ (fderiv ℝ F x)
  D2 := lin₃ (hess F x)
  curl v w := curl x hx v w
  curl2 m v w := by
    have dF : HasFDerivAt F (fderiv ℝ F x) x :=
      ((sF.contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have d1 : ∀ v, HasFDerivAt (fun y => F y v)
        ((ContinuousLinearMap.apply ℝ A v).comp (fderiv ℝ F x)) x := fun v =>
      (ContinuousLinearMap.apply ℝ A v).hasFDerivAt.comp x dF
    have dd : HasFDerivAt (fderiv ℝ F) (hess F x) x := hess_deriv (at_two oU sF hx)
    have da : ∀ v, HasFDerivAt (fun y => fderiv ℝ F y v)
        ((ContinuousLinearMap.apply ℝ (W →L[ℝ] A) v).comp (hess F x)) x := fun v => by
      have h := (ContinuousLinearMap.apply ℝ (W →L[ℝ] A) v).hasFDerivAt (x := fderiv ℝ F x)
      exact h.comp x dd
    have d2 : ∀ v w, HasFDerivAt (fun y => fderiv ℝ F y v w)
        ((ContinuousLinearMap.apply ℝ A w).comp
          ((ContinuousLinearMap.apply ℝ (W →L[ℝ] A) v).comp (hess F x))) x := fun v w =>
      (ContinuousLinearMap.apply ℝ A w).hasFDerivAt.comp x (da v)
    have e : (fun y => fderiv ℝ F y v w-fderiv ℝ F y w v) =ᶠ[𝓝 x]
        fun y => F y w*F y v-F y v*F y w := by
      filter_upwards [oU.mem_nhds hx] with y hy using curl y hy v w
    have u := (((d2 v w).sub (d2 w v)).congr_of_eventuallyEq e.symm).unique
      (((d1 w).mul' (d1 v)).sub ((d1 v).mul' (d1 w)))
    have u' := congrArg (fun T : W →L[ℝ] A => T m) u
    change hess F x m v w-hess F x m w v = (F x w*fderiv ℝ F x m v+fderiv ℝ F x m w*F x v)-
      (F x v*fderiv ℝ F x m w+fderiv ℝ F x m v*F x w) at u'
    change hess F x m v w-hess F x m w v = (fderiv ℝ F x m w*F x v+F x w*fderiv ℝ F x m v)-
      (fderiv ℝ F x m v*F x w+F x v*fderiv ℝ F x m w)
    rw [u']; abel
  symm m v w := congrArg (fun T : W →L[ℝ] A => T w) (hess_symm (at_two oU sF hx) m v)
end Jet

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
