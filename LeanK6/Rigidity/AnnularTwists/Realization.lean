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

public import LeanK6.Rigidity.AnnularTwists.SplitLoop
public import LeanK6.Rigidity.AnnularTwists.TubeCurve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

variable {α : Type*} (p : List α)

def dehnClasses : Set (SphereClasses p) :=
  {g | ∃ (f : framedHomeos p) (A : Collar), Tube.SmoothShell A ∧ A.Avoids (Start p) ∧
    A.Dehn f.val ∧ classOf p f = g}
def annularClasses : Set (SphereClasses p) :=
  {g | ∃ (f : framedHomeos p) (A : Collar), A.Avoids (Start p) ∧
    A.Dehn f.val ∧ classOf p f = g}

theorem annular_of_dehn : dehnClasses p ⊆ annularClasses p := by
  rintro _ ⟨f,A,_,ha,hd,rfl⟩
  exact ⟨f,A,ha,hd,rfl⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
