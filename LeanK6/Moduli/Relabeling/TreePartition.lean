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

public import LeanK6.Moduli.Relabeling.TreeBasic
public import LeanK6.Moduli.MarkedSpheres.Partitions
public import LeanK6.Moduli.RootStacks.Equations.SewBands

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open Moduli Orbifold
open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open LeanK6.PeriodMaps.Sphere.Geo LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped Classical

variable {m n : ℕ} (e : m + 1 = n) (d : Partition n)

def permutation : Equiv.Perm (Fin m) := positions m (position e d).braid

theorem permutes_seam :
    cut (permutation e d)
      (@Sew.Band.seamCut _ _ _ _ (boundaryJoin e d) ⟨big_two e d⟩ ⟨small_two e d⟩) =
      Moduli.Partitions.cut e d :=
  Subtype.ext (Moduli.Partitions.reindex e d)

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
