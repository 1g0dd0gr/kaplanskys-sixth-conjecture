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

public import LeanK6.Rigidity.Pentagon.Route
public import LeanK6.Rigidity.Pentagon.Arrangement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Graft

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open Orbifold Slots
variable {β : ℕ → ℕ}

namespace Arrangement

def vary (d : Arrangement β m r) : Inward.placement β m r 1 ⟶ d.parameters := fun j =>
  letI : Fact (2 ≤ size β j.val.val) := ⟨j.property⟩
  let v := d.ordered j.val.val (Nat.le_of_lt_succ j.val.isLt)
  let w := d.sizes j.val.val (Nat.le_of_lt_succ j.val.isLt)
  Inward.toBoundary (Branch.put_chamber v w) (Branch.put_lifted v w)

theorem vary_label (d : Arrangement β m r) (j : Slot β m) :
    root_paths j.property (Inward.labels _ r 1)
      ((d.branch j.val.val).put (d.sizes j.val.val (Nat.le_of_lt_succ j.val.isLt))) (d.vary j) =
        1 := by
  let : Fact (2 ≤ size β j.val.val) := ⟨j.property⟩
  let v := d.ordered j.val.val (Nat.le_of_lt_succ j.val.isLt)
  let w := d.sizes j.val.val (Nat.le_of_lt_succ j.val.isLt)
  exact Inward.toBoundary_label (Branch.put_chamber v w) (Branch.put_lifted v w)

theorem vary_standard (β : ℕ → ℕ) (m r : ℕ) [NeZero r] :
    (standard β m r 0).vary = Inward.specialize β m r := by
  funext j
  apply (root_paths j.property (Inward.labels _ r 1) (Inward.labels _ r 0)).injective
  exact (vary_label _ j).trans (Inward.specialize_label β m r j).symm

end Arrangement

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
