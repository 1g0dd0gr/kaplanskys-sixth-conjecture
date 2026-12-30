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

public import LeanK6.Rigidity.MotionOfMarks.MotionDepth
public import LeanK6.Rigidity.MotionOfMarks.MotionEdges
public import LeanK6.Rigidity.MotionOfMarks.MotionFrame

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

variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)
abbrev PhaseVector := (T.Knob → ℤ) × (J → ℤ)

variable {T}
def positionVector (k : T.Knob) : T.PhaseVector := (Pi.single k 1,0)
def frameVector (T : ExpansionData z) (b : J → ℤ) : T.PhaseVector := (0,b)
def markVector (T : ExpansionData z) (i : J) : T.PhaseVector := frameVector T (Pi.single i 1)
def localFrame (C : Finset J) : J → ℤ := fun i => if i ∈ C then 1 else 0

theorem all_positions :
    (∑ k : T.Knob, positionVector k) = ((1,0) : T.PhaseVector) := by
  apply Prod.ext
  · funext i
    rw [Prod.fst_sum,Finset.sum_apply]
    simp [positionVector,Pi.single_apply]
  rw [Prod.snd_sum]
  simp [positionVector]

theorem all_markings (b : J → ℤ) :
    (∑ i : J, b i • markVector T i) = frameVector T b := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp [markVector,frameVector]
  funext i
  rw [Prod.snd_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [markVector,frameVector]
  · intro j _ ne
    simp [markVector,frameVector,Pi.single_eq_of_ne (Ne.symm ne)]
  simp

variable (gl : SphericalChart.StableWitness.Gluing T)
 (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

def edgeVector (C : T.Seam) : T.PhaseVector :=
  positionVector (seamDial gl C) + frameVector T (localFrame C.val)

include gl in
theorem all_child_frames :
    (∑ C : T.Seam, T.contact C.val • frameVector T (localFrame C.val)) =
      frameVector T (T.depthVector A) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp [frameVector]
  funext i
  rw [Prod.snd_sum,Finset.sum_apply]
  have u := contact_sum gl A i
  rw [Finset.sum_subtype T.seams (fun _ => Iff.rfl)] at u
  simpa only [Prod.snd_smul,frameVector,Pi.smul_apply,nsmul_eq_mul,localFrame,depthVector] using! u

theorem assembled_vectors (b : J → ℤ) :
    (∑ C : T.Seam, T.contact C.val • edgeVector gl C) + (∑ i : J, b i • markVector T i) =
      (∑ C : T.Seam, T.contact C.val • positionVector (seamDial gl C)) +
        frameVector T (b + T.depthVector A) := by
  simp only [edgeVector,smul_add,Finset.sum_add_distrib,all_child_frames gl A,all_markings]
  rw [add_assoc]
  apply congrArg (_ + ·)
  simp [frameVector,add_comm]

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
