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

public import LeanK6.Rigidity.Cohomology.Geometry.RingPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Coordinate rotations generate the fundamental group of a finite product of punctured
planes.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace Latitude
open Atlas Punctures

namespace Torus

variable {J : Type*} [DecidableEq J]
abbrev base (J : Type*) := fun _ : J => one.upper
abbrev Wind (J : Type*) := J → Multiplicative ℤ
def axis (j : J) : Wind J := Pi.mulSingle j (Multiplicative.ofAdd 1)

def cord (j : J) (z : Needle) : J → Needle := fun i => if i=j then z else one.upper

theorem cord_cont (j : J) : Continuous (cord j) := by
  apply continuous_pi
  intro i
  unfold cord
  by_cases h : i=j <;> simp [h] <;> fun_prop

theorem cord_base (j : J) : cord j one.upper = base J := by ext; simp [cord,base]

def group (J : Type*) : Wind J ≃* FundamentalGroup (J → Needle) (base J) :=
  (MulEquiv.piCongrRight (fun _ => degree.symm)).trans
    (PathClasses.pi (Y:=fun _ : J => Needle) (base J))

def arc (j i : J) : Path one.upper one.upper :=
  if i=j then Block.ringPath else Path.refl one.upper

def circular (j : J) : Path (base J) (base J) :=
  Path.pi (as:=base J) (bs:=base J) (χ:=fun _ : J => Needle) (arc j)

theorem circular_apply (j : J) (u) :
    circular j u = cord j (Block.ringPath u) := by
  funext i
  change arc j i u = _
  by_cases h : i=j <;> simp [arc,cord,h]

theorem wind_axis (j : J) : group J (axis j) = PathClasses.loop (circular j) := by
  have e : (fun i => degree.symm (axis j i)) = fun i => PathClasses.loop (arc j i) := by
    funext i
    by_cases h : i=j
    · subst i
      rw [axis,Pi.mulSingle_eq_same,← degree_rotation,MulEquiv.symm_apply_apply,
        arc,ite_eq_left rfl,rotation_door]
      rfl
    · rw [axis,Pi.mulSingle_eq_of_ne h,map_one,arc,ite_eq_right h,PathClasses.refl]
  change PathClasses.pi (Y:=fun _ : J => Needle) (base J) (fun i => degree.symm (axis j i)) = _
  rw [e,PathClasses.pi_loop]
  rfl

theorem generated [Fintype J] : Subgroup.closure (range (axis (J:=J))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have decomp : (∏ i : J, axis i ^ (z i).toAdd) = z := by
    funext j
    rw [Finset.prod_apply,Finset.prod_eq_single j]
    · rw [Pi.pow_apply,axis,Pi.mulSingle_eq_same,← ofAdd_zsmul,zsmul_eq_mul,mul_one]
      rfl
    · intro i _ h
      rw [Pi.pow_apply,axis,Pi.mulSingle_eq_of_ne (Ne.symm h),one_zpow]
    · simp
  rw [← decomp]
  exact Subgroup.prod_mem _ fun i _ =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_range_self i)) _

end Torus
end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
