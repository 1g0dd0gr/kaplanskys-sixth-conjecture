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

public import LeanK6.Rigidity.TangentDirections.SmoothClasses

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
open ColoredDisk ColoredDisk.FramedLifts Endpoint

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

def vectorIdentify : GroupAt p h y ≃* SmoothTangentClasses p :=
  (identify p h y).trans (smoothIdentify p (by omega))

theorem vectorIdentify_push {π : young p.get} (A : Representative p π) :
    vectorIdentify p h y (framedSpherePush p h y (diskElement p A)) =
      smoothClassOf p (fromAffine p (endpoint p A)) := by
  rw [vectorIdentify,MulEquiv.trans_apply,smoothIdentify,MulEquiv.trans_apply,
    tangentIdentify_push,smoothComparison_classOf]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
end
