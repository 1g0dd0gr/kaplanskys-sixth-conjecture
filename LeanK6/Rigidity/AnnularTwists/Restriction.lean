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

public import LeanK6.Rigidity.AnnularTwists.Travel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

variable {U : Set TwoSphere} {F : Ambient}

namespace Outside

theorem pole_fixed (h : Outside U F) : F ∞ = ∞ := h.fixed ∞ h.pole

abbrev plane (h : Outside U F) := finitePart F h.pole_fixed

theorem fix_plane (h : Outside U F) (z : ℂ) (hz : (z : TwoSphere) ∈ U) :
    h.plane z = z :=
  OnePoint.coe_injective ((finitePart_eq _ _ _).trans (h.fixed z hz))

theorem restriction (h : Outside U F) (hf : Smooth.Diffeo F) : Fixed U h.plane := by
  have f : ContDiff ℝ 1 h.plane := (hf.forward.plane h.pole_fixed).of_le (by simp)
  refine ⟨⟨f,finitePart_bijective _ _,?_,?_⟩,h.fix_plane⟩
  · obtain ⟨a,b,hb⟩ := h.zone
    exact ⟨b,hb.positive.trans_le hb.le,fun z hz =>
      h.fix_plane z (connectedComponentIn_subset _ _ (hb.farOut z hz))⟩
  intro z
  have hi : F⁻¹ ∞ = ∞ := F.symm_apply_eq.mpr h.pole_fixed.symm
  have g : ContDiff ℝ 1 (finitePart F⁻¹ hi) := (hf.backward.plane hi).of_le (by simp)
  have he : finitePart F⁻¹ hi ∘ h.plane = id := by
    funext w
    apply OnePoint.coe_injective
    rw [Function.comp_apply,finitePart_eq,plane,finitePart_eq]
    exact F.symm_apply_apply w
  have hd := ((g.differentiable one_ne_zero _).hasFDerivAt.comp z
    (f.differentiable one_ne_zero z).hasFDerivAt).fderiv
  rw [he,fderiv_id] at hd
  apply Function.LeftInverse.injective (g := fderiv ℝ (finitePart F⁻¹ hi) (h.plane z))
  intro w
  exact congrArg (fun A : Differential.Matrix => A w) hd.symm

end Outside

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
