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

public import LeanK6.Rigidity.TangentDirections.MarkedVector
public import LeanK6.Rigidity.TangentDirections.LinearSteps
public import LeanK6.Rigidity.TangentDirections.Reduction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Tangent

open Differential

def interpolate (u : ℂ → ℂ) (s : I) : ℂ → ℂ := id + s.val • (u-id)

theorem interpolate_apply (u : ℂ → ℂ) (s : I) (z : ℂ) :
    interpolate u s z = z + s.val • (u z - z) := rfl

theorem interpolate_zero (u : ℂ → ℂ) : interpolate u 0 = id := by
  funext z
  simp [interpolate_apply]

theorem interpolate_end (u : ℂ → ℂ) : interpolate u 1 = u := by
  funext z
  simp [interpolate_apply]

theorem interpolate_derivative {u : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ u z) (s : I) :
    fderiv ℝ (interpolate u s) z = ContinuousLinearMap.id ℝ ℂ +
      s.val • (fderiv ℝ u z - ContinuousLinearMap.id ℝ ℂ) :=
  ((hasFDerivAt_id _).add ((h.hasFDerivAt.sub (hasFDerivAt_id _)).const_smul s.val)).fderiv

theorem interpolate_smooth {u : ℂ → ℂ} (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z) :
    SmoothNear (interpolate u) := by
  intro t
  filter_upwards [continuousAt_snd.tendsto.eventually hu] with q hq
  exact contDiffAt_id.add ((hq.sub contDiffAt_id).const_smul q.1.val)

theorem interpolate_family {u : ℂ → ℂ} (h₀ : u 0 = 0) (hc : ContDiffAt ℝ 1 u 0)
    (hp : oriented (fderiv ℝ u 0)) : Family (interpolate u) := by
  refine ⟨fun t => by simp [interpolate_apply,h₀],fun t => ?_,fun s => ?_⟩
  · rw [interpolate_derivative (hc.differentiableAt one_ne_zero)]
    refine ⟨?_,segment_pos hp.2 t⟩
    change Complex.I + t.val • (fderiv ℝ u 0 Complex.I - Complex.I) = _
    rw [hp.1,sub_self,smul_zero,add_zero]
  have e : ∀ᶠ q in 𝓝 (s,(0:ℂ)), ContDiffAt ℝ 1 u q.2 :=
    continuousAt_snd.tendsto.eventually (hc.eventually (by simp))
  filter_upwards [e.eventually_nhds] with q hq
  have hv := hq.self_of_nhds
  have ht : ContinuousAt (fun a : I × ℂ => a.1.val) q :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
  refine ⟨continuousAt_snd.add (ht.smul
    ((hv.continuousAt.comp continuousAt_snd).sub continuousAt_snd)),
    contDiffAt_id.add ((hv.sub contDiffAt_id).const_smul q.1.val),?_⟩
  apply ((continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ)).add
    (ht.smul (((hv.continuousAt_fderiv one_ne_zero).comp continuousAt_snd).sub
      (continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ))))).congr_of_eventuallyEq
  filter_upwards [hq] with w hw
  exact interpolate_derivative (hw.differentiableAt one_ne_zero) w.1

theorem Carries.path {x y : ℂ} {f : Ambient} (h : Carries x y f) (hf : Smooth.Global f) :
    ∃ v : LocalFamily, Family v ∧ SmoothNear v ∧ Static v 0 ∧ Coordinates x y f (v 1) := by
  obtain ⟨u,e,L,d,k⟩ := h
  have hc := e.smooth hf
  refine ⟨interpolate u,interpolate_family e.origin (hc.self_of_nhds.of_le (by simp)) ?_,
    interpolate_smooth hc,?_,?_⟩
  · rwa [d.fderiv]
  · rw [Static,interpolate_zero]
  rwa [interpolate_end]

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
