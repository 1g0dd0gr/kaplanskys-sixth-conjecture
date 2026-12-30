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

public import LeanK6.Rigidity.AnnularTwists.Realization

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

variable {α : Type*} (p : List α)
open Atlas.Punctures

def rotateFrame (i j : Fin p.length) : Path one.upper one.upper :=
  if j = i then expAtI else Path.refl one.upper

def rotateMark (i : Fin p.length) : Path (Start p) (Start p) :=
  (Path.refl (origin p.length)).prod
    (Path.pi (as:=Torus.base (Fin p.length)) (bs:=Torus.base (Fin p.length))
      (χ:=fun _ => Needle) (rotateFrame p i))

theorem turn_axis (i : Fin p.length) :
    Torus.group (Fin p.length) (Torus.axis i) = PathClasses.loop ((rotateMark p i).map continuous_snd) := by
  have e : (fun j => degree.symm (Torus.axis i j)) =
      (fun j => PathClasses.loop (rotateFrame p i j)) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [Torus.axis,Pi.mulSingle_eq_same,← degree_rotation,MulEquiv.symm_apply_apply,
        rotation_door,rotateFrame,ite_eq_left rfl]
      exact (PathClasses.hom expAtI_positive.some).symm
    rw [Torus.axis,Pi.mulSingle_eq_of_ne h,map_one,rotateFrame,ite_eq_right h,PathClasses.refl]
  change PathClasses.pi (Y:=fun _ : Fin p.length => Needle) (Torus.base (Fin p.length))
    (fun j => degree.symm (Torus.axis i j)) = _
  rw [e,PathClasses.pi_loop]
  rfl

theorem mark_loop (i : Fin p.length) : readLoop p (rotateMark p i) = mark p i := by
  change _ = upstairs p (1,Torus.group _ (Torus.axis i))
  rw [turn_axis]
  rfl

def markingClasses : Set (SphereClasses p) :=
  {g | ∃ (f : framedHomeos p) (i : Fin p.length),
    Pushed f.val (rotateMark p i) ∧ classOf p f = g}

variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

include h y in
theorem marking_eq : markingClasses p = range (markClass p) := by
  ext g
  constructor
  · rintro ⟨f,i,ha,rfl⟩
    exact ⟨i,by rw [loop_class p h y ha,mark_loop,image_mark]⟩
  rintro ⟨i,rfl⟩
  obtain ⟨A,e,_⟩ := DiskIsotopy.exists_trail (rotateMark p i)
  have hp : Pushed (A.sphere 1) (rotateMark p i) := e ▸ Pushed.disk A
  let f : framedHomeos p := ⟨_,A.diffeo 1,1,hp.finish⟩
  exact ⟨f,i,hp,by rw [loop_class p h y (f:=f) hp,mark_loop,image_mark]⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
