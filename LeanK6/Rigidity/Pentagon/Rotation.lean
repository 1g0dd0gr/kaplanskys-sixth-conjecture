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

public import LeanK6.Rigidity.Pentagon.Frame
public import LeanK6.Moduli.RootStacks.Rotations.TurnIntegrated

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.ColoredSpheres.Braid
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli
open scoped Classical


variable (hm : 2 ≤ 3)

def turnSlice (r : ℕ) [NeZero r] : Slice hm hm (turnFour r) where
  base := RootAlgebra.Sew.Turning.rotation r
  lift := turnover
  act := turnover_act
  hol := turnover_hol hm
  square := RootAlgebra.Sew.Turning.rotation_square r

end LeanK6.Divisibility.RootForms.Refinement
end
