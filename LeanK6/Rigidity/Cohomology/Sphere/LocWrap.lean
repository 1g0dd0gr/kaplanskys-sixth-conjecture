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

public import LeanK6.Rigidity.Cohomology.Sphere.LocPowers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Compare a full turn after ramification with the corresponding
positive power in the unramified fundamental group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ}
namespace Latitude
open Atlas Punctures

open Filter
open scoped unitInterval
variable {n : ℕ}

namespace Ramification
open Atlas.PathClasses

def bead (z : Needle) : Needle := ⟨phase z,Circle.coe_ne_zero _⟩

theorem bead_cont : Continuous bead := (continuous_subtype_val.comp phase_cont).subtype_mk _

theorem bead_base : bead one.upper = star := by
  apply Subtype.ext
  change (phase one.upper : ℂ) = 1
  simp

def unitLoop : Path star star :=
  (Block.ringPath.map bead_cont).cast bead_base.symm bead_base.symm

end Ramification
end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
