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
public import LeanK6.Moduli.Stacks.Presentations.ClosedHermitianForm
public import LeanK6.Rigidity.HarmonicForms.Projective

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Harmonic Linearization

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
local instance : CompleteSpace M := FiniteDimensional.completeSpace ℂ M

variable {x : E} {f : E → M} {g : E → M →L[ℂ] M}

def pull (f : E → M) (g : E → M →L[ℂ] M) (z : E) : E →L[ℂ] E :=
  (star₀ E M (fderiv ℂ f z)).comp ((g z).comp (fderiv ℂ f z))

theorem pull_inner (v w : E) :
    Inner.inner ℂ (pull f g x v) w =
      Inner.inner ℂ (g x (fderiv ℂ f x v)) (fderiv ℂ f x w) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

omit [FiniteDimensional ℂ E] in
theorem smooth_comp {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {a : E → B →L[ℂ] C} {b : E → A →L[ℂ] B}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun z => (a z).comp (b z)) x := by
  have i : ContDiff ℝ ∞ fun p : (B →L[ℂ] C) × (A →L[ℂ] B) => p.1.comp p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℂ)).contDiff.restrict_scalars ℝ
  exact i.contDiffAt.comp x (ha.prodMk hb)

theorem pull_smooth (h : ContDiffAt ℂ ∞ f x) (k : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (pull f g) x := by
  have d := (h.fderiv_right (m:=∞) (by simp)).restrict_scalars ℝ
  exact smooth_comp ((star₀ E M).contDiff.contDiffAt.comp x d) (smooth_comp k d)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] in
theorem apply_deriv {a : E → E →L[ℂ] M} {D : E →L[ℝ] E →L[ℂ] M} (h : HasFDerivAt a D x)
    (v : E) : HasFDerivAt (fun z => a z v)
      (((ContinuousLinearMap.apply ℂ M v).restrictScalars ℝ).comp D) x :=
  ((ContinuousLinearMap.apply ℂ M v).restrictScalars ℝ).hasFDerivAt.comp x h

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] in
theorem comp_deriv {a : E → E →L[ℂ] M} {D : E →L[ℝ] E →L[ℂ] M} (h : HasFDerivAt a D x)
    (k : HasFDerivAt g (0 : E →L[ℝ] M →L[ℂ] M) x) (e : g x = 1) :
    HasFDerivAt (fun z => (g z).comp (a z)) D x := by
  have b := ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := E) (F := M) (G := M)).hasFDerivAt
    (g x, a x)).restrictScalars ℝ
  refine (b.comp x (k.prodMk h)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change (g x).comp (D v) + (0 : M →L[ℂ] M).comp (a x) = D v
  rw [e,ContinuousLinearMap.zero_comp,add_zero]
  rfl

theorem pull_deriv (h : ContDiffAt ℂ ∞ f x) (k : HasFDerivAt g (0 : E →L[ℝ] M →L[ℂ] M) x) (e : g x = 1)
    (v w u : E) :
    fderiv ℝ (fun y => fundamental (pull f g) y w u) x v =
      (Inner.inner ℂ (fderiv ℂ f x w) (fderiv ℂ (fderiv ℂ f) x v u) +
        Inner.inner ℂ (fderiv ℂ (fderiv ℂ f) x v w) (fderiv ℂ f x u)).im := by
  have d := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.restrictScalars ℝ
  have a := Complex.imCLM.hasFDerivAt.comp x
    ((apply_deriv (comp_deriv d k e) w).inner ℂ (apply_deriv d u))
  have hd : HasFDerivAt (fun y => fundamental (pull f g) y w u) _ x :=
    a.congr_of_eventuallyEq (Eventually.of_forall fun z => congrArg Complex.im (pull_inner w u))
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,Complex.imCLM_apply,
    ContinuousLinearMap.comp_apply,fderivInnerCLM_apply]
  rw [e]
  rfl

theorem pull_closed (h : ContDiffAt ℂ ∞ f x) (k : HasFDerivAt g (0 : E →L[ℝ] M →L[ℂ] M) x) (e : g x = 1)
    (v w u : E) : dOmega (pull f g) x v w u = 0 := by
  have t := h.isSymmSndFDerivAt (by simp)
  rw [dOmega,pull_deriv h k e,pull_deriv h k e,pull_deriv h k e,t v u,t w v,t u w]
  rw [← inner_conj_symm (fderiv ℂ f x w),
      ← inner_conj_symm (fderiv ℂ f x u),
      ← inner_conj_symm (fderiv ℂ f x v)]
  simp only [Complex.add_im,Complex.conj_im]
  ring

end LeanK6.Divisibility.RootMetric
end
