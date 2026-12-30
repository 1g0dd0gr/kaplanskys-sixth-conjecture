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

public import LeanK6.Rigidity.AnnularTwists.LiftTurn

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
open Rotate Latitude Geo.PointCollisions Geo.Latitude.Ramification LocalSystems.Arithmetic.Curve

variable {α : Type*} (p : List α)

theorem split_loop (a : Path (Start p) (Start p)) (z : Torus.Wind (Fin p.length))
    (hz : Torus.group (Fin p.length) z = PathClasses.loop (a.map continuous_snd)) :
    readLoop p a = braid p (FramedLifts.forget p (readLoop p a)) * wind p z := by
  let t := PathClasses.loop (a.map continuous_fst)
  let b := artin p (Geo.push (ccont p) (origin p.length) t)
  have h : readLoop p a = braid p b * wind p z := by
    rw [show braid p b = upstairs p (t,1) from (upstairs_braid p t).symm]
    change readLoop p a = upstairs p _ * upstairs p (1,Torus.group _ z)
    rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul,hz]
    rfl
  have hb : FramedLifts.forget p (readLoop p a) = b := by
    rw [h,map_mul,forget_braid,forget_wind,mul_one]
  rw [hb]
  exact h

theorem loop_motion (a : Path (Start p) (Start p)) (x : Motion p.length)
    (hb : FramedLifts.forget p (readLoop p a) = orderedIn p x.1)
    (hw : Torus.group _ x.2 = PathClasses.loop (a.map continuous_snd)) :
    readLoop p a = motionLift p x := by
  rw [split_loop p a x.2 hw,hb]
  rfl


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
