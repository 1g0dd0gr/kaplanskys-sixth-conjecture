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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Forgetting the frame in the colored framed quotient preserves the rigid loop and its
Artin class.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Sphere.ColoredDisk
open Set Topology
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false

variable {α : Type*} (w : List α)

def framedPoints : C(FramedLifts.Space w,Points w.length) where
  toFun := Quotient.lift (fun x => q x.1) (by
    rintro x _ ⟨p,rfl⟩
    exact (q_permute p.val x.1).symm)
  continuous_toFun := (FramedLifts.orbitMap w).continuous_iff.mpr
    ((full w.length).cont.comp continuous_fst)

variable (S : Finset (Fin w.length)) (c : ℂ) {r : ℝ}
  (x : Cell (regions S c r)) (frames : FramedLifts.Frames w.length)

theorem framedPoints_rigid :
    (((rigidFramed S c x frames).map (FramedLifts.deck w).cont).map
      (framedPoints w).continuous) = (rigid S c x).map (full w.length).cont := rfl

theorem rigid_framed_artin (hr : 0 < r)
    (stem : Path (FramedLifts.projectFramed w (FramedLifts.startPoint w.length))
      (FramedLifts.projectFramed w (x.val,frames))) :
    ∃ g : Disk w.length, (identification w.length).e
      (push (framedPoints w).continuous
        (FramedLifts.projectFramed w (FramedLifts.startPoint w.length))
        (loop ((stem.trans ((rigidFramed S c x frames).map (FramedLifts.deck w).cont)).trans stem.symm))) =
      g * (twist w.length 0 S.card)⁻¹ * g⁻¹ := by
  rw [push_loop,Path.map_trans,Path.map_trans,←Path.map_symm,framedPoints_rigid]
  exact rigid_artin_read S c hr x (stem.map (framedPoints w).continuous)

end LeanK6.PeriodMaps.Sphere.Geo.Rotate
end
