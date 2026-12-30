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

public import LeanK6.Rigidity.PeripheralLoops.Fundamental
public import LeanK6.ColoredSpheres.Cabling.Quad

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

open RootForms.Collar RealLift PowerSumCurve
variable {r : ℕ} [NeZero r]

open LeanK6.PeriodMaps.Family Harmonic

variable (r : ℕ) [NeZero r] (b : Bool)

local notation "hm" => Nat.le_succ 2

abbrev vertex (r : ℕ) [NeZero r] := rootPoint (corner r false).proj
abbrev GroupAt (r : ℕ) [NeZero r] := (vertex r ⟶ vertex r)

def path : Path (corner r false) (corner r b) := by
  cases b
  · exact Path.refl _
  exact ⟨RealLift.segment r, rfl,rfl⟩

def road : vertex r ⟶ rootPoint (corner r b).proj :=
  rootSegment ((Path.Homotopic.Quotient.mk (path r b)).map (rootForget 3 r))

theorem road_read :
    root_paths hm (corner r false) (corner r b) (road r b) = 1 :=
  root_segment_one hm (Path.Homotopic.Quotient.mk (path r b))

theorem fixed : code r b • corner r b = corner r b := by
  cases b
  · refine start_fixed (chambers r) (g := fourGroup r (Four.zero r)) ?_
    rw [four_zero]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)) (Subgroup.inv_mem _ ?_)
    all_goals exact clutch_range _ _ _ (by omega) (by omega) (by omega)
  refine finish_fixed (chambers r) (g := fourGroup r (Four.one r)) ?_
  rw [four_one]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)) (Subgroup.inv_mem _ ?_)
  all_goals exact clutch_range _ _ _ (by omega) (by omega) (by omega)

structure Lift (p : Path Plane.center Plane.center) where
  H : Square (corner r b).proj (gaugeAt r b)
  smooth : H.Punctured
  projection : ∀ t, coordinate (H.rim t) = ((p t).val : OnePoint ℂ)
  approach : ∀ s, H.start s = (RealLift.segment r (half b s)).proj

def actual : Lift r b (Plane.peripheral b) :=
  ⟨contraction r b,punctured r b,Plane.circles_lifted r b,start r b⟩

def Lift.based {p : Path Plane.center Plane.center} (L : Lift r b p) : GroupAt r :=
  road r b ≫ L.H.transported ≫ Groupoid.inv (road r b)

theorem Lift.read {p : Path Plane.center Plane.center} (L : Lift r b p) :
    root_loops hm (corner r false) (L.based r b) = code r b := by
  have e : L.based r b ≫ road r b = road r b ≫ L.H.transported := by
    simp only [based,Category.assoc,Groupoid.inv_comp,Category.comp_id]
  have a := congrArg (root_paths hm (corner r false) (corner r b)) e
  rw [root_paths_comp hm _ (corner r false),root_paths_comp hm _ (corner r b),
    road_read,mul_one,one_mul,
    L.H.specializes ((rotate_turns (code r b) _).trans (congrArg Bundle.TotalSpace.proj (fixed r b)))] at a
  exact a.trans (root_jump hm _ (fixed r b))

def gamma : GroupAt r := (actual r b).based r b

theorem gamma_read : root_loops hm (corner r false) (gamma r b) = code r b :=
  (actual r b).read r b

theorem marking_fixed (i : Fin 4) :
    fourGroup r (Four.rotation r i) • corner r false = corner r false := by
  refine start_fixed (chambers r) (g := fourGroup r (Four.rotation r i)) ?_
  rw [four_rotation,fourTurn]
  split_ifs with hi
  · exact Subgroup.inv_mem _ (clutch_range _ _ _ (by omega) (by omega) (by omega))
  · exact Subgroup.inv_mem _ (clutch_range _ _ _ (by omega) (by omega) (by omega))

def gammaMark (i : Fin 4) : GroupAt r :=
  rootJump (turns 3 r (fourGroup r (Four.rotation r i)))
    ((rotate_turns _ _).trans (congrArg Bundle.TotalSpace.proj (marking_fixed r i)))

theorem mark_read (i : Fin 4) :
    root_loops hm (corner r false) (gammaMark r i) = fourGroup r (Four.rotation r i) :=
  root_jump hm _ (marking_fixed r i)

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
