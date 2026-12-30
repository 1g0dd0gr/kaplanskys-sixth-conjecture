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

public import LeanK6.Rigidity.AnnularTwists.Poles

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

open Rotate

variable {m : ℕ} {x : Ordered m} {F : Ambient}

theorem pullback {y : Ordered m} {T : Ambient} {p : Path x y} (hp : Pushed T p)
    {b : Path y y} (hb : Pushed (T * F * T⁻¹) b) :
    Pushed F ((p.trans b).trans p.symm) := by
  have h := (hp.trans hb).trans hp.inverse
  rw [mul_assoc T F, mul_assoc T (F * T⁻¹), mul_assoc F T⁻¹,
    inv_mul_cancel,mul_one,inv_mul_cancel_left] at h
  exact h

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
