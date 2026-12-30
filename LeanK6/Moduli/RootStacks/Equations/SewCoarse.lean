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

public import LeanK6.Moduli.RootStacks.Equations.SewRead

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

variable (h : Grafted J C D G)

def shape (x : Coarse C R) (y : Coarse D R) (z : G.Free) : R :=
  read h x y (anchors z.1).ne (k:=z.2.val)
    (by rw [(anchors z.1).join_eq];exact z.2.property.1.1)

def normal (x : Coarse C R) (y : Coarse D R) (V : G.Node) : R :=
  read h x y (axis V).above.ne (k:=(axis V).j)
    (by rw [(axis V).above.join_eq];exact (G.parent_above V).1 (axis V).below.right)

theorem shape_map (f : R →+* S) (x : Coarse C R) (y : Coarse D R) :
    f ∘ shape h x y = shape h (x.push f) (y.push f) :=
  funext fun _ => read_map h f x y _ _

theorem normal_map (f : R →+* S) (x : Coarse C R) (y : Coarse D R) :
    f ∘ normal h x y = normal h (x.push f) (y.push f) :=
  funext fun _ => read_map h f x y _ _

theorem shape_complex (x : Coarse C ℂ) (y : Coarse D ℂ) :
    shape h x y = (G.recover (clutch J x.curve y.curve)).1 :=
  funext fun _ => read_complex h x y _ _

theorem normal_complex (x : Coarse C ℂ) (y : Coarse D ℂ) :
    normal h x y = G.normals (clutch J x.curve y.curve) :=
  funext fun _ => read_complex h x y _ _

theorem admissible (x : Coarse C R) (y : Coarse D R) :
    IsUnit (denominator (shape h x y) (normal h x y)) := by
  obtain ⟨A,_,_,d,u,v,f,rfl,rfl⟩ := generic_pair x y
  rw [← shape_map,← normal_map,← denominator_map]
  apply IsUnit.map
  apply d.unit
  intro g
  rw [denominator_map,shape_map,normal_map,shape_complex,normal_complex]
  exact (Coarse.fromCurve _ (clutch_locus h (u.push g).curve_mem (v.push g).curve_mem)).admissible

def weld (x : Coarse C R) (y : Coarse D R) : Coarse G R :=
  ⟨shape h x y,normal h x y,admissible h x y⟩

theorem weld_map (f : R →+* S) (x : Coarse C R) (y : Coarse D R) :
    (weld h x y).push f = weld h (x.push f) (y.push f) :=
  Coarse.ext (shape_map h f x y) (normal_map h f x y)

theorem weld_complex (x : Coarse C ℂ) (y : Coarse D ℂ) :
    (weld h x y).curve = clutch J x.curve y.curve := by
  have e : weld h x y = Coarse.fromCurve _ (clutch_locus h x.curve_mem y.curve_mem) :=
    Coarse.ext (shape_complex h x y) (normal_complex h x y)
  rw [e,Coarse.curve_fromCurve]

theorem detected_common (d : Detected R) {x : Coarse C R} {y : Coarse C' R}
    (e : ∀ f : R →+* ℂ, (x.push f).Common (y.push f)) : x.Common y := by
  have o : x.Meets C' := by
    apply d.unit
    intro f
    rw [Test.map];exact (e f).meets
  have g (f : R →+* ℂ) : y.push f = (x.move C' o).push f :=
    (e f).eq.trans (x.move_map _ o).symm
  exact ⟨o,Coarse.ext (funext fun i => d.equal fun f =>
    congrFun (congrArg Coarse.shape (g f)) i) (funext fun i =>
    d.equal fun f => congrFun (congrArg Coarse.normal (g f)) i)⟩

variable {G' : Tree n} (h' : Grafted J C' D' G')

theorem weld_common {x : Coarse C R} {y : Coarse D R} {x' : Coarse C' R} {y' : Coarse D' R}
    (e : x.Common x') (v : y.Common y') : (weld h x y).Common (weld h' x' y') := by
  obtain ⟨A,_,_,d,u,b,u',b',a,o,f,rfl,rfl,rfl,rfl⟩ := generic_common e v
  rw [← weld_map,← weld_map]
  apply Coarse.Common.push
  apply detected_common d
  intro g
  rw [weld_map,weld_map,Coarse.Common.complex,weld_complex,weld_complex,
    Coarse.Common.complex.mp (a.push g),Coarse.Common.complex.mp (o.push g)]

end Sew

end LeanK6.Divisibility.RootAlgebra
end
