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

public import LeanK6.Rigidity.MotionOfMarks.MotionRegroup

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData

open Multiplicative
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

variable {α : Type*} (w : List α) {r : ℝ} (a : T.Thin r)
 (e : Fin w.length ≃ J) (f : Frames w.length)
 (s : Path (basepoint w) (projectFramed w (a.orbit e 1,f)))

def phasePair : Multiplicative T.PhaseVector →*
    (FundamentalGroup T.Dials 1 × FundamentalGroup (Frames w.length) f) where
  toFun v := (windDial (ofAdd v.toAdd.1),windFrames e f (ofAdd v.toAdd.2))
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' u v := Prod.ext
    (map_mul windDial (ofAdd u.toAdd.1) (ofAdd v.toAdd.1))
    (map_mul (windFrames e f) (ofAdd u.toAdd.2) (ofAdd v.toAdd.2))

def Thin.multiturn : Multiplicative T.PhaseVector →* Γ w :=
  (a.crossing w e f s).comp (phasePair w e f)

theorem Thin.multiturn_axis (k : T.Knob) :
    a.multiturn w e f s (ofAdd (positionVector k)) = a.crossing w e f s (loop (spoke k),1) := by
  change a.crossing w e f s (windDial (ofAdd (Pi.single k (1 : ℤ))),windFrames e f 1) = _
  rw [windDial_axis,map_one]

theorem Thin.multiturn_frame (b : J → ℤ) :
    a.multiturn w e f s (ofAdd (frameVector T b)) =
      frameOnlyLoop w (a.orbit e 1) f (framePath e f b) s := by
  change a.crossing w e f s (windDial 1,windFrames e f (ofAdd b)) = _
  rw [map_one,windFrames_loop,Thin.crossing_frame]

theorem Thin.multiturn_drive (b : J → ℤ) :
    a.multiturn w e f s (ofAdd (1,b)) =
      a.crossing w e f s (loop driving,windFrames e f (ofAdd b)) := by
  change a.crossing w e f s (windDial (ofAdd 1),windFrames e f (ofAdd b)) = _
  rw [windDial_one]

def Thin.markTurn (i : J) : Γ w := a.multiturn w e f s (ofAdd (markVector T i))

theorem Thin.markTurn_eq (i : J) :
    a.markTurn w e f s i =
      frameOnlyLoop w (a.orbit e 1) f (framePath e f (Pi.single i 1)) s :=
  a.multiturn_frame w e f s _

variable (gl : SphericalChart.StableWitness.Gluing T)
 (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

def Thin.edgeTurn (C : T.Seam) : Γ w := a.multiturn w e f s (ofAdd (edgeVector gl C))

theorem Thin.edgeTurn_eq (C : T.Seam) :
    a.edgeTurn w e f s gl C = atLoop w s
      (((spoke (seamDial gl C)).map (a.orbit e).continuous).prod
        (framePath e f (localFrame C.val))) := by
  have eq : edgeVector gl C =
      ((Pi.single (seamDial gl C) 1,localFrame C.val) : T.PhaseVector) := by
    simp [edgeVector,positionVector,frameVector]
  rw [Thin.edgeTurn,eq]
  change a.crossing w e f s
    (windDial (ofAdd (Pi.single (seamDial gl C) (1 : ℤ))),
      windFrames e f (ofAdd (localFrame C.val))) = _
  rw [windDial_axis,windFrames_loop,Thin.crossing_loop]

private theorem prodMap_apply {G H B : Type*} [Group G] [Group H] [Group B]
    (u : G →* H) (x : G) (y : B) : u.prodMap (MonoidHom.id B) (x,y) = (u x,y) :=
  rfl

include gl A in
theorem Thin.dropped_axis (k : T.Knob) (h : k ∉ T.supported) :
    a.multiturn w e f s (ofAdd (positionVector k)) = 1 := by
  rw [Thin.multiturn_axis,Thin.crossing,MonoidHom.comp_apply,MonoidHom.comp_apply,
    MonoidHom.comp_apply,prodMap_apply,axis_trivial a e gl A h,
    Prod.mk_one_one]
  simp only [map_one]

theorem Thin.repeated_axis (C : T.Seam) (k : Fin T.degree) (h : k ∈ T.dates C.val) :
    a.multiturn w e f s (ofAdd (positionVector (T:=T) (k,C.val))) =
      a.multiturn w e f s (ofAdd (positionVector (seamDial gl C))) := by
  simp only [Thin.multiturn_axis,Thin.crossing,MonoidHom.comp_apply,prodMap_apply]
  rw [seam_axis gl C a e k h]

theorem Thin.multitwist (b : J → ℤ) :
    a.crossing w e f s (loop driving,windFrames e f (ofAdd (b + T.depthVector A))) =
      (powers (a.edgeTurn w e f s gl) (fun C => T.contact C.val) ++
        zpowers (a.markTurn w e f s) b).prod := by
  rw [←Thin.multiturn_drive]
  exact grouped_product gl A _ (a.dropped_axis w e f s gl A) (a.repeated_axis w e f s gl) b

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
