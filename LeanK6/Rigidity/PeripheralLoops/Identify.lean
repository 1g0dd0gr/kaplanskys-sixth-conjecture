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

public import LeanK6.Rigidity.PeripheralLoops.CirclePaths
public import LeanK6.Rigidity.PeripheralLoops.Gaps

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



namespace Plane
open Paths

def outbound (b : Bool) : Path center (outside b) where
  toFun t := peripheral b (left t)
  continuous_toFun := (peripheral b).continuous.comp left.continuous
  source' := by rw [left_zero,Path.source]
  target' := turn b

def inbound (b : Bool) : Path (outside b) center where
  toFun t := peripheral b (right t)
  continuous_toFun := (peripheral b).continuous.comp right.continuous
  source' := by rw [← together,turn]
  target' := by rw [right_one,Path.target]

theorem parts (b : Bool) : (outbound b).trans (inbound b) = peripheral b := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split
  · apply congrArg (peripheral b)
    apply Subtype.ext
    change (2*(t:ℝ))/2 = _
    ring
  · apply congrArg (peripheral b)
    apply Subtype.ext
    change (1+(2*(t:ℝ)-1))/2 = _
    ring

theorem route (b : Bool) :
    walk (peripheral b) =
      reach (b:=b) (x:=outside b) (.inl (away b)) ≫
        Groupoid.inv (reach (b:=(!b)) (x:=outside b) (.inl (away b))) := by
  have a := arrive (outbound b) (b:=b) (first_sheet b) (Or.inl (away b))
  have d := along (inbound b) (b:=(!b)) (second_sheet b) (Or.inl (away b)) (centered _)
  rw [reach_center] at d
  have e : walk (inbound b) = Groupoid.inv (reach (b:=(!b)) (x:=outside b) (.inl (away b))) := by
    apply (cancel_epi (reach (b:=(!b)) (x:=outside b) (.inl (away b)))).mp
    rw [d,Groupoid.comp_inv]
  rw [← parts b,walk_trans,a,e]

theorem identified (b : Bool) : walk (peripheral b) = loop b := by
  rw [route]
  cases b
  · rfl
  rw [loop,ite_eq_left rfl,switch,Groupoid.vertexGroup.inv_eq_inv,IsIso.inv_comp,
    Groupoid.inv_eq_inv,Groupoid.inv_eq_inv,IsIso.inv_inv]

def circuit (b : Bool) : Loops := walk (peripheral b)

theorem read_circuit {G : Type} [Group G] (a : Bool → G) (b : Bool) :
    representation (steps a) center (circuit b) = a b := by rw [circuit,identified,read_loop]

theorem peripheral_generate :
    Subgroup.closure (Set.range circuit) = ⊤ := by
  have h : circuit = loop := funext identified
  rw [h]
  exact generated

theorem circles_lifted (r : ℕ) [NeZero r] (b : Bool) (t : I) :
    coordinate ((contraction r b).rim t) = ((peripheral b t).val : OnePoint ℂ) :=
  projected r b 1 t

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
