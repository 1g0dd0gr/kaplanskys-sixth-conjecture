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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoLift

@[expose] public section

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.Latitude.Ramification
open LeanK6.PeriodMaps.Atlas.PathClasses

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {f : X → Y}

def aim (hf : Continuous f) (e : f x = y) : FundamentalGroup X x →* FundamentalGroup Y y :=
  e ▸ push hf x

@[simp] theorem aim_loop (hf : Continuous f) (e : f x = y) (p : Path x x) :
    aim hf e (loop p) = loop ((p.map hf).cast e.symm e.symm) := by
  subst y
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.Latitude.Ramification
