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

public import LeanK6.Moduli.RootStacks.Equations.SewRetract

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


variable (h : Grafted J C D G)

theorem class_graft (h : Grafted J C D G) : G.classOf = clutch J C.classOf D.classOf :=
  Curves.injective (h.trans (clutch_coords J C.classOf D.classOf).symm)

theorem out_class (h : Grafted J C D G) : Curves.retain (outMap J) G.classOf = C.classOf := by
  rw [class_graft h,out_retain]

theorem in_class (h : Grafted J C D G) : Curves.retain (inMap J) G.classOf = D.classOf := by
  rw [class_graft h,in_retain]

open Retain

def getL : Coarse G R → Coarse C R := keep (outMap J) (out_class h)
def getR : Coarse G R → Coarse D R := keep (inMap J) (in_class h)

theorem getL_push (f : R →+* S) (x : Coarse G R) :
    (getL h x).push f = getL h (x.push f) := keep_push _ _ _ _

theorem getR_push (f : R →+* S) (x : Coarse G R) :
    (getR h x).push f = getR h (x.push f) := keep_push _ _ _ _

theorem getL_complex (x : Coarse G ℂ) :
    (getL h x).curve = Curves.retain (outMap J) x.curve := keep_complex _ _ _

theorem getR_complex (x : Coarse G ℂ) :
    (getR h x).curve = Curves.retain (inMap J) x.curve := keep_complex _ _ _

theorem getL_weld (x : Coarse C R) (y : Coarse D R) : getL h (weld h x y) = x := by
  obtain ⟨A,_,_,d,u,v,f,rfl,rfl⟩ := generic_pair x y
  rw [← weld_map,← getL_push]
  apply congrArg (Coarse.push f)
  apply detected_eq d
  intro g
  rw [getL_push,weld_map,getL_complex,weld_complex,out_retain]

theorem getR_weld (x : Coarse C R) (y : Coarse D R) : getR h (weld h x y) = y := by
  obtain ⟨A,_,_,d,u,v,f,rfl,rfl⟩ := generic_pair x y
  rw [← weld_map,← getR_push]
  apply congrArg (Coarse.push f)
  apply detected_eq d
  intro g
  rw [getR_push,weld_map,getR_complex,weld_complex,in_retain]

theorem common_weld (h' : Grafted J C' D' G') {x : Coarse C R} {y : Coarse D R}
    {x' : Coarse C' R} {y' : Coarse D' R} :
    (weld h x y).Common (weld h' x' y') ↔ x.Common x' ∧ y.Common y' := by
  refine ⟨fun e => ?_,fun p => weld_common h h' p.1 p.2⟩
  have a : (getL h (weld h x y)).Common (getL h' (weld h' x' y')) :=
    keep_common _ _ _ e
  have b : (getR h (weld h x y)).Common (getR h' (weld h' x' y')) :=
    keep_common _ _ _ e
  rw [getL_weld,getL_weld] at a
  rw [getR_weld,getR_weld] at b
  exact ⟨a,b⟩

end Sew

end LeanK6.Divisibility.RootAlgebra
end
