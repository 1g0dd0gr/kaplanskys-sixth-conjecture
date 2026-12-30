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

public import LeanK6.Moduli.Relabeling.CurvePoints
public import LeanK6.Moduli.MarkedSpheres.Relabel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint

variable (c : Disk m) (X : Section (roots m r) O)
    (p : Stable m r) (h : (curve (m:=m) (r:=r) X).base = forget p)

include h in
theorem curve_marking :
    (curve (m:=m) (r:=r) (((relabel (positions m c) r).lift O).obj X)).base =
      forget (c • p) := by
  rw [curve_relabel,Moduli.relabel,h]

def markingIso (h : (curve (m:=m) (r:=r) X).base = forget p) :
    RootCurve.fromStable (c • p) ≅
      curve (m:=m) (r:=r) (((relabel (positions m c) r).lift O).obj X) :=
  asIso (show RootCurve.fromStable (c • p) ⟶ _ from
    Classical.choice (RootCurve.trivialize Fact.out _ (RootCurve.around _)
      (curve_marking c X p h)))

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

