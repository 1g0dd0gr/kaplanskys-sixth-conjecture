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

public import LeanK6.Rigidity.AnnularTwists.Supported
public import LeanK6.Rigidity.Cohomology.Sphere.BoundaryStable
public import LeanK6.Rigidity.CutMonodromy.CutClassification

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

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

abbrev actionHom : FramedLifts.Γ p →* SphereClasses p :=
  (identify p h y).toMonoidHom.comp (framedSpherePush p h y)

abbrev Start (p : List α) := startPoint p.length

def readLoop (a : Path (Start p) (Start p)) : FramedLifts.Γ p :=
  PathClasses.loop (a.map (FramedLifts.deck p).cont)

theorem loop_disk (a : Path (Start p) (Start p)) :
    readLoop p a = disk p (g:=1) a := by
  rw [disk,close_mk]
  rfl

theorem loop_class {f : framedHomeos p} {a : Path (Start p) (Start p)} (ha : Pushed f.val a) :
    classOf p f = actionHom p h y (readLoop p a) := by
  obtain ⟨A,e,_⟩ := DiskIsotopy.exists_trail a
  have hm : Pushed (A.sphere 1) a := e ▸ Pushed.disk A
  have e' : readLoop p a = diskElement p (g:=1) A := by rw [loop_disk,diskElement,e]
  rw [e']
  change classOf p f = identify p h y (framedSpherePush p h y (diskElement p (g:=1) A))
  rw [identify_push,quotient_isotopy]
  exact ⟨1,(ha.relative_iff h hm).mpr (Path.Homotopic.refl _)⟩

theorem loop_forget (a : Path (Start p) (Start p)) :
    (FramedLifts.forget p (readLoop p a)).val = (readOrdered (a.map continuous_fst))⁻¹ :=
  forget_ordered_loop p a

theorem image_mark (i : Fin p.length) :
    actionHom p h y (mark p i) = markClass p i :=
  (markClass_eq p h y i).symm

theorem image_cut (A : LabeledCut p.length) :
    actionHom p h y (motionLift p A.motion) = cutClass p A :=
  (ofDisk_eq p h y _).symm

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
