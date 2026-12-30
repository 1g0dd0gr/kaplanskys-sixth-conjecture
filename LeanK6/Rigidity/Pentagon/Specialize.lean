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

public import LeanK6.Rigidity.Pentagon.Charts
public import LeanK6.Rigidity.BoundaryForms.Filling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open Orbifold

variable (β : ℕ → ℕ) (n s : ℕ) [NeZero s]

def placement (t : I) : Slots.Parameters β n s := fun j =>
  rootPoint (labels (Slots.size β j.val.val) s t).proj

def specialize : placement β n s 1 ⟶ placement β n s 0 := fun j =>
  letI : Fact (2 ≤ Slots.size β j.val.val) := ⟨j.property⟩
  throughCharts (Slots.size β j.val.val) s

theorem specialize_eq (j : Slots.Slot β n) :
    specialize β n s j = rootSegment ((Path.Homotopic.Quotient.mk
      (segment (Slots.size β j.val.val) s)).map (rootForget _ s)) := by
  let : Fact (2 ≤ Slots.size β j.val.val) := ⟨j.property⟩
  exact throughCharts_eq _ _

theorem specialize_label (j : Slots.Slot β n) :
    root_paths j.property (labels _ s 1) (labels _ s 0) (specialize β n s j) = 1 := by
  rw [specialize_eq,root_segment_one]

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
