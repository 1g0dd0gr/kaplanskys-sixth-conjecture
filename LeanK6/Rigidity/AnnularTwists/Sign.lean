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

public import LeanK6.Rigidity.AnnularTwists.OneTurn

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

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open CompactDiffeo

namespace Polar

variable {A : Collar} {T F : Ambient} {q G : ℂ → ℂ} {a b Q : ℝ} {U : Set TwoSphere}
variable {χ : ℝ → ℝ}

theorem Action.turn (k : Action G q χ) (c : Primitive.Coordinates A T q)
    (hL : T A.left = ((0:ℂ):TwoSphere)) (hR : T A.right = ∞)
    (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q)
    (op : IsOpen U) (o : ((0:ℂ):TwoSphere) ∈ U) :
    let j := Index.ind (fun t => ring q (positiveCircle t))
    let n := Polar.turn G ((a/2:ℝ):ℂ)
    n = j ∨ n = -j := by
  have g := k.difference c hL hR f h D op o
  have t := deform c hL (v:=fun t => Circle.exp (χ (radius t)))
    (Circle.exp.continuous.comp (k.cont.comp_continuous radius_cont radius_mem))
    (by rw [radius,blend_left,k.one]) (by rw [radius,blend_right,k.two])
  have e := k.once c hL
  dsimp only at e ⊢
  omega

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
