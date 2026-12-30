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

public import LeanK6.Rigidity.Cohomology.Sphere.Quotient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)

def invariantEval (b : invariantRing p h) (x : SphereSpace p h) : ℂ :=
  sphereInvariantHomeo p h x b

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.Algebraic
