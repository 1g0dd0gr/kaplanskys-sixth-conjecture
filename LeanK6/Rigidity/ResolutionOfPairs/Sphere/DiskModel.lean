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

public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.PuncturedCharts
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.LinearSystem
public import LeanK6.Rigidity.BoundaryArcs.BranchRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

open LeanK6.ProjectiveChart Topology Algebraic
open SNC
variable {α:Type*} (p:List α) (h:3≤p.length)

namespace LinearSystem
variable {p h} {D:InitialCompactification p h} (L:LinearSystem p h D)
  {m:ℕ} (A:Boundary L.includeX m)
def transverse_disk (b:↥((Set.range L.includeX)ᶜ)) (i:Fin (A.count b)) (t:ℂ) : L.Space:=by
  letI : Nonempty (Fin (A.count b)):=Fin.pos_iff_nonempty.mp (A.pos b)
  exact (A.patch b).whole (fullPin (0:smoothPart m (A.count b)) i (extendDisk t))

def Holomorphic : Prop :=
  ∀ b : ↥((Set.range L.includeX)ᶜ),
    letI : Nonempty (Fin (A.count b)) := Fin.pos_iff_nonempty.mp (A.pos b)
    Nonempty (Branch.Chart L (A.patch b).whole)

end LinearSystem

/-- The resolution condition for the graph models used in the monodromy tests. -/
def LogModel : Prop :=
  ∃(D:InitialCompactification p h) (L:LinearSystem p h D) (m:ℕ)
    (A:Boundary L.includeX m), L.Holomorphic A

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
