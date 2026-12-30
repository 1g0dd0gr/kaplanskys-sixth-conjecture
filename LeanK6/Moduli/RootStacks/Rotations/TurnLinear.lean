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

public import LeanK6.Moduli.RootStacks.Rotations.TurnScale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

variable [Algebra ℂ R] [Algebra ℂ S]
variable {C D : Tree 3} {x : Coarse C R} {y : Coarse D R}
local notation "h₃" => (by decide : 2 ≤ 3)

theorem weight_value {x : Coarse C ℂ} {y : Coarse D ℂ} (h : x.Common y)
    (k : Index 3) : (flip_common h).weight h₃ k * adjust y k =
    adjust x k * h.weight h₃ (pick k) := by
  obtain ⟨u,e⟩ := forget_surjective 1 x.curve
  have d := e.trans (Coarse.Common.complex.mp h).symm
  have a : u ∈ C.vicinity := mem_locus.mp (e.symm ▸ x.curve_mem)
  have b : u ∈ D.vicinity := mem_locus.mp (d.symm ▸ y.curve_mem)
  have w : forget (mirror u) = (flipBase x).curve := by rw [mirror_base,e,flip_complex]
  have g := scale_adjust a b (rotate_one _) k
  rw [map_one,scale_one h₃ (flip_common h) w,scale_one h₃ h e,adjust_one x e,adjust_one y d] at g
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  exact g

def left (h : x.Common y) (k : Index 3) := (flip_common h).weight h₃ k * adjust y k

def right (h : x.Common y) (k : Index 3) := adjust x k * h.weight h₃ (pick k)

theorem left_map (f : R →+* S) (h : x.Common y) (k : Index 3) :
    Units.map f.toMonoidHom (left h k) = left (h.push f) k := by
  rw [left,left,map_mul,Coarse.Common.weight_push,adjust_map]
  congr 2 <;> exact flip_map _ _

theorem right_map (f : R →+* S) (h : x.Common y) (k : Index 3) :
    Units.map f.toMonoidHom (right h k) = right (h.push f) k := by
  rw [right,right,map_mul,Coarse.Common.weight_push,adjust_map]

theorem weight (h : x.Common y) (k : Index 3) :
    (flip_common h).weight h₃ k * adjust y k = adjust x k * h.weight h₃ (pick k) := by
  obtain ⟨A,_,_,d,u,v,w,z,a,_,f,rfl,_,rfl,_⟩ := generic_common h h
  have e : left a k = right a k := by
    apply Units.ext
    apply d.equal
    intro g
    exact congrArg Units.val ((left_map g a k).trans
      ((weight_value (a.push g) k).trans (right_map g a k).symm))
  exact (left_map f a k).symm.trans
    ((congrArg (Units.map f.toMonoidHom) e).trans (right_map f a k))

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
