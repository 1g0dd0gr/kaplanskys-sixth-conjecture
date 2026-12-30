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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoIdentification

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.HarmonicDifferentials.Pluri.Pentagon.Axis
open LeanK6.ColoredSpheres.Braid DiskBraids Sphere.Geo Sphere.Geo.Sheet
variable {m : ℕ}
def readC {x y : Conf m} (u : Path x y) : Disk m :=
  (Sphere.Geo.Sheet.atlas m).T (u.map (full m).cont)

theorem positive_trivial {x : Conf m} (hx : x ∈ area (horizontal m)) :
    readC (Sphere.Geo.Sheet.start hx) = 1 := by
  change (Sphere.Geo.Sheet.atlas m).T (chord (origin_mem _) hx) = 1
  rw [leg _ (chord_inside _ _),gauge_q hx,sorted (g:=1) hx,Sphere.Geo.positive.one]

end LeanK6.PeriodMaps.HarmonicDifferentials.Pluri.Pentagon.Axis
