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

public import LeanK6.Rigidity.TangentDirections.OrientationCharts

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped OnePoint Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

open Tangent Differential

variable {f : Ambient} {p : TwoSphere} {u : ℂ → ℂ} {x : ℂ} {M : Matrix}

theorem positive_chart (hf : Global f)
    (k : ∀ᶠ z : ℂ in 𝓝 x, f (coordinate p z) = coordinate (f p) (u z))
    (d : HasFDerivAt u M x) :
    PositiveAt f (coordinate p x) ↔ 0 < jacobian M := by
  obtain ⟨a,A,ha,da,ja,ra⟩ := recenter p x
  obtain ⟨b,B,_,db,jb,rb⟩ := recenter (f p) (u x)
  obtain ⟨v,L,h⟩ := Jet.exists_at hf (coordinate p x)
  rw [h.positive_iff]
  apply sign_cancel ja jb
  let c := fun z : ℂ => x+z
  have dc : HasFDerivAt c (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id _).const_add x
  have hc : c 0 = x := add_zero _
  have tc : Tendsto c (𝓝 0) (𝓝 x) := by
    simpa only [hc] using! dc.continuousAt.tendsto
  have ta : Tendsto a (𝓝 0) (𝓝 0) := by
    simpa only [ha] using! da.continuousAt.tendsto
  let w := fun z => u (c z) - u x
  have dw : HasFDerivAt w M 0 :=
    ((show HasFDerivAt u M (c 0) from hc.symm ▸ d).comp 0 dc).sub_const _
  have hw : w 0 = 0 := by unfold w; rw [hc,sub_self]
  have tw : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw] using! dw.continuousAt.tendsto
  have e : v ∘ a =ᶠ[𝓝 0] b ∘ w := by
    filter_upwards [tc.eventually k,ta.eventually h.rule,tw.eventually rb,ra] with z hz hs ht hr
    rw [k.self_of_nhds,← hr] at hs
    rw [show u x + w z = u (c z) from add_sub_cancel _ _] at ht
    exact OnePoint.coe_injective ((coordinate (f p) (u x) |> coordinate).injective
      (hs.symm.trans (hz.trans ht)))
  have d₁ := (show HasFDerivAt v L (a 0) by rw [ha]; exact h.deriv).comp 0 da
  have d₂ := (show HasFDerivAt b B (w 0) by rw [hw]; exact db).comp 0 dw
  exact d₁.unique (d₂.congr_of_eventuallyEq e)

end Smooth
end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
