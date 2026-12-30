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

public import LeanK6.Moduli.Stacks.Linearization.Coordinates
public import LeanK6.Moduli.Stacks.Linearization.Frame
public import LeanK6.Moduli.Stacks.Linearization.Jet

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanK6.Divisibility.Linearization
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

namespace Coordinates

variable (c : Coordinates E) {a : E → E →L[ℂ] E}

def push (a : E → E →L[ℂ] E) (z : E) : E →L[ℂ] E :=
  transform (fderiv ℂ c.f (c.g z)) (a (c.g z))

theorem push_forward (a : E → E →L[ℂ] E) :
    ∀ᶠ z in 𝓝 (0 : E), c.push a (c.f z) = transform (fderiv ℂ c.f z) (a z) := by
  filter_upwards [c.left] with z hz
  rw [push,hz]

theorem pull (a : E → E →L[ℂ] E) :
    ∀ᶠ z in 𝓝 (0 : E), a (c.g z) = transform (fderiv ℂ c.g z) (c.push a z) := by
  filter_upwards [c.g_tendsto.eventually c.left_jacobian,c.right] with z hj hr
  rw [hr] at hj
  change (fderiv ℂ c.g z).comp (fderiv ℂ c.f (c.g z)) = 1 at hj
  rw [push,← transform_comp,hj,transform_one]

theorem push_smooth (h : ∃ U ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ a U) :
    ∃ U ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ (c.push a) U := by
  obtain ⟨U,u,v⟩ := h
  have u' : ∀ᶠ z in 𝓝 (0 : E), U ∈ 𝓝 z := eventually_eventually_nhds.mpr u
  refine ⟨{z | ContDiffAt ℝ ∞ (c.push a) z},?_,fun x hx =>
    (show ContDiffAt ℝ ∞ (c.push a) x from hx).contDiffWithinAt⟩
  change ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ ∞ (c.push a) z
  filter_upwards [c.g_near,c.g_tendsto.eventually c.f_near,c.g_tendsto.eventually u']
    with z hg hf hu
  have d := (hf.fderiv_right (m := ∞) (by simp)).restrict_scalars ℝ
  have t := (starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)).toContinuousLinearMap.contDiff (n := ∞)
  exact (d.mul ((v.contDiffAt hu).mul (t.contDiffAt.comp (c.g z) d))).comp z
    (hg.restrict_scalars ℝ)

theorem push_symm
    (h : ∀ᶠ x in 𝓝 (0 : E), ∀ v w, Inner.inner ℂ (a x v) w = Inner.inner ℂ v (a x w)) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ v w, Inner.inner ℂ (c.push a x v) w = Inner.inner ℂ v (c.push a x w) := by
  filter_upwards [c.g_tendsto.eventually h] with z hz
  intro v w
  simp only [push,transform,ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_left (fderiv ℂ c.f (c.g z)),hz]

theorem push_posdef
    (h : ∀ᶠ x in 𝓝 (0 : E), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (a x v) v).re) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (c.push a x v) v).re := by
  filter_upwards [c.g_tendsto.eventually h,c.right_jacobian] with z hz hj
  intro v hv
  simp only [push,transform,ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  refine hz _ (fun e => hv ?_)
  change (fderiv ℂ c.f (c.g z)).comp (fderiv ℂ c.g z) = 1 at hj
  have w := congrArg ContinuousLinearMap.adjoint hj
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_one] at w
  have t := DFunLike.congr_fun w v
  rw [ContinuousLinearMap.comp_apply,e,map_zero] at t
  exact t.symm

theorem push_flat
    (h : HasFDerivAt (fun z => transform (fderiv ℂ c.f z) (a z))
      (0 : E →L[ℝ] E →L[ℂ] E) 0) : fderiv ℝ (c.push a) 0 = 0 := by
  have h' : HasFDerivAt (fun z => transform (fderiv ℂ c.f z) (a z))
      (0 : E →L[ℝ] E →L[ℂ] E) (c.g 0) := by rw [c.g_zero]; exact h
  have t := h'.comp 0 ((c.g_near.self_of_nhds.differentiableAt
    (by simp)).hasFDerivAt.restrictScalars ℝ)
  rw [ContinuousLinearMap.zero_comp] at t
  exact t.fderiv

omit [FiniteDimensional ℂ E] in
theorem zero_of_pointwise {D : E →L[ℝ] E →L[ℂ] E} (u : HasFDerivAt a D 0)
    (h : ∀ v, D v = 0) : HasFDerivAt a (0 : E →L[ℝ] E →L[ℂ] E) 0 :=
  (show D = 0 from ContinuousLinearMap.ext h) ▸ u

theorem push_normal (h : Normal a) (u : HasFDerivAt c.f (1 : E →L[ℂ] E) 0)
    (v : HasFDerivAt (fderiv ℂ c.f) (0 : E →L[ℂ] E →L[ℂ] E) 0) : Normal (c.push a) := by
  refine ⟨c.push_smooth h.smooth,c.push_symm h.symm,c.push_posdef h.posdef,?_,c.push_flat ?_⟩
  · rw [push,c.g_zero,u.fderiv,transform_one,h.one]
  have d := v.restrictScalars ℝ
  refine zero_of_pointwise (d.mul' (h.deriv.mul' d.star)) (fun w => ?_)
  change fderiv ℂ c.f 0 * (a 0 * star (0 : E →L[ℂ] E) + (0 : E →L[ℂ] E) * star (fderiv ℂ c.f 0))
    + (0 : E →L[ℂ] E) * (a 0 * star (fderiv ℂ c.f 0)) = 0
  simp

end Coordinates

end LeanK6.Divisibility.Linearization
end

