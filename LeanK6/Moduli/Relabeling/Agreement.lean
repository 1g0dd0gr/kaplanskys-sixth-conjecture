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

public import LeanK6.Moduli.Relabeling.CurveLabels
public import LeanK6.Moduli.Relabeling.Partitions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover LeanK6.PeriodMaps.Spheres
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold
open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open Moduli.Grafted Moduli.Partitions

attribute [local instance] high low

variable {n : ℕ} (e : m + 1 = n) (d : Partition n) {x y : Sources e d r}
local notation "J" => boundaryJoin e d

open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

def markedValue (c : Disk m) (X Y : Gerbe.Reading m r) (u : X.point ⟶ Y.point) : Twisted m r :=
  ((Marking.reading c X).encode (Marking.reading c Y)
    (((relabel (positions m c) r).lift complexPoint).map u)).val

theorem agrees_on_branch (v : partitionPoint e d x ⟶ partitionPoint e d y) :
    ((Charts.reading e d x).encode (Charts.reading e d y) v).val =
      markedValue (position e d).braid (Gerbe.glued J x) (Gerbe.glued J y)
        (Charts.original e d v) :=
  (Charts.encoded_original e d v).trans (Marking.encoded (position e d).braid
    (Gerbe.glued J x) (Gerbe.glued J y) (Charts.original e d v)).symm

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
