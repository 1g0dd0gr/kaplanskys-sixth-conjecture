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

public import LeanK6.Rigidity.CutMonodromy.CutPartitions
public import LeanK6.Rigidity.Monodromy.Node

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

namespace LabeledCut
open LeanK6.Divisibility.MonodromyArithmetic NodeFamily
variable {α : Type*} (p : List α)

def test (x : LocalSystems.Tests p) : LabeledCut p.length :=
  mk x.1.out⁻¹ (leftEnd p x) (width p x) x.2.property

theorem test_side (x : LocalSystems.Tests p) : (test p x).side = child p x := by
  ext i
  rw [mem,mem_child,route_labels]
  simp only [test,map_inv]
  rfl

theorem test_lift (x : LocalSystems.Tests p) :
    motionLift p (test p x).motion = nodeLift p x := by
  have s : orderedIn p (test p x).motion.1 = LocalSystems.node p x := by
    apply Subtype.ext
    change (test p x).motion.1.val = _
    rw [strands]
    simp only [test,inv_inv]
    rfl
  have w : (test p x).motion.2 = (winding p x)⁻¹ := by
    funext i
    rw [frames,test_side,Pi.inv_apply]
    simp only [child,Finset.mem_filter,Finset.mem_univ,true_and,moving,winding]
    split <;> rfl
  change braid p (orderedIn p (test p x).motion.1) * wind p (test p x).motion.2 = _
  rw [w,s,map_inv]
  rfl

structure Presentation (A : LabeledCut p.length) where
  x : LocalSystems.Tests p
  g : colored p
  route_eq : A.c = g.val * x.1.out⁻¹
  start : A.a = leftEnd p x
  width_eq : A.t = width p x

def present (A : LabeledCut p.length) : Presentation p A := by
  let q : Disk p.length ⧸ colored p := ↑(A.c⁻¹)
  have hq : (↑(A.c⁻¹) : Disk p.length ⧸ colored p) = ↑q.out := q.out_eq.symm
  have hg : A.c * q.out ∈ colored p := by
    simpa only [inv_inv] using QuotientGroup.eq.mp hq
  have b := A.upper
  let j : LocalSystems.Interval p.length := ⟨(⟨A.a,by omega⟩,⟨A.t,by omega⟩),b⟩
  refine ⟨(q,j),⟨A.c * q.out,hg⟩,?_,rfl,rfl⟩
  change A.c = A.c * q.out * q.out⁻¹
  rw [mul_inv_cancel_right]

namespace Presentation
variable {p} {A : LabeledCut p.length} (B : Presentation p A)

def labels : young p.get := ⟨(positions p.length B.g.val)⁻¹,by
  rw [← track]
  exact Subgroup.inv_mem _ (Subtype.property _)⟩

theorem marks (i : Fin p.length) : i ∈ A.side ↔ B.labels.val i ∈ child p B.x := by
  rw [mem,mem_child,route_labels,B.start,B.width_eq,B.route_eq,map_mul,map_inv]
  have e : (positions p.length B.g.val * (positions p.length B.x.1.out)⁻¹).symm i =
      positions p.length B.x.1.out (B.labels.val i) := by
    rw [← Equiv.Perm.inv_def,mul_inv_rev,inv_inv]
    rfl
  rw [e]

theorem stable (ha : A.Stable) :
    2 ≤ width p B.x ∧ width p B.x + 2 ≤ p.length := by
  have e : A.side.card = (child p B.x).card := by
    apply Finset.card_bij (fun i _ => B.labels.val i)
    · exact fun i hi => (B.marks i).mp hi
    · exact fun _ _ _ _ h => B.labels.val.injective h
    · intro i hi
      refine ⟨B.labels.val.symm i,(B.marks _).mpr ?_,Equiv.apply_symm_apply _ _⟩
      rw [Equiv.apply_symm_apply]
      exact hi
  rw [card,card_child] at e
  rw [← e]
  exact ha

theorem motion_eq : A.motion = conjMotion B.g.val (test p B.x).motion := by
  rw [motion,B.route_eq,B.start,B.width_eq,compose]
  rfl

variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

theorem turn_eq : turn p h y A = framedSpherePush p h y (braid p B.g) *
    framedSpherePush p h y (nodeLift p B.x) * (framedSpherePush p h y (braid p B.g))⁻¹ := by
  rw [turn,push,MonoidHom.comp_apply,B.motion_eq,change_labels,test_lift,map_mul,map_mul,map_inv]

end Presentation
end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
