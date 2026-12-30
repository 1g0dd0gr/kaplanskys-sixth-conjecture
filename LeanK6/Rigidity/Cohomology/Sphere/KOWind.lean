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

public import LeanK6.Rigidity.Cohomology.Sphere.KOWave

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
open Set Topology Filter
set_option maxHeartbeats 650000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4600
set_option synthInstance.maxHeartbeats 110000
set_option linter.unusedSectionVars false

open scoped unitInterval
open LeanK6.ColoredSpheres.Braid DiskBraids
open Geo Geo.PointCollisions Geo.Sheet Geo.Petal.Pulse Pencil Atlas
set_option linter.unusedVariables false


namespace Meridian

theorem winding {m l t : ℕ} (h : l+t ≤ m) :
    (atlas m).T (rim.map (image_cont m l t)) = twist m l t := by
  let c (w : I) (z : I) := PointCollisions.image m l t (band w z)
  have hc : Continuous (Function.uncurry c) := (image_cont m l t).comp band_cont
  have h₀ (v : I) : c v 0 ∈ U (horizontal m) := down (PointCollisions.right (l:=l) (t:=t) (band v 0) (anchor v))
  have h₁ (u : I) : c u 1 ∈ U (horizontal m) := by
    rw [show c u 1 = c u 0 from congrArg (PointCollisions.image m l t) (show band u 1=band u 0 from Subtype.ext (end_drift u))]
    exact h₀ u
  exact (constant c hc h₀ h₁ _ (bulk.square.map (image_cont m l t)) (fun _ => rfl)
    (fun u => congrArg (PointCollisions.image m l t) (first u).symm)).trans (PointCollisions.trace bulk h)

end Meridian
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
