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

public import LeanK6.Moduli.RootStacks.Equations.SewCoarse
public import LeanK6.Moduli.MarkedSpheres.Boundary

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


omit [Algebra ℂ R] in
theorem detected_eq (d : Detected R) {x y : Coarse G R}
    (e : ∀ f : R →+* ℂ, (x.push f).curve = (y.push f).curve) : x = y := by
  have h (f : R →+* ℂ) := Coarse.curve_injective (e f)
  exact Coarse.ext (funext fun i => d.equal fun f => congrFun (congrArg Coarse.shape (h f)) i)
    (funext fun i => d.equal fun f => congrFun (congrArg Coarse.normal (h f)) i)

namespace Retain

variable (p : Fin m ↪ Fin n) (ha : Curves.retain p G.classOf = T.classOf)
include ha

theorem locus {x : Curves n} (h : x ∈ G.locus) : Curves.retain p x ∈ T.locus := by
  intro i j e k b
  have d := p.injective.ne e
  have u : k ∈ support T.classOf.coords i j := by
    change k ∈ support T.coord i j
    rwa [(T.fork e).domain]
  rw [← ha, Curves.retain_coords, mem_support] at u
  rw [Curves.retain_coords,mem_support]
  apply mem_support.mp (h _ _ d _)
  rw [← (G.fork d).domain,mem_support]
  exact u

def atFree (z : T.Free) : Formula (1 : Test G) :=
  Formula.read (p (first z.1)) (p z.2.val) (p (second z.1))
    (fun x _ => by
      have h := locus_finite (locus p ha x.curve_mem) (anchors z.1) z.2.property.1.1
      rw [Curves.retain_coords] at h
      exact mem_support.mpr h)

def atNode (V : T.Node) : Formula (1 : Test G) :=
  Formula.read (p (axis V).i) (p (axis V).j) (p (axis V).k)
    (fun x _ => by
      have h := locus_finite (locus p ha x.curve_mem) (axis V).above
        ((T.parent_above V).1 (axis V).below.right)
      rw [Curves.retain_coords] at h
      exact mem_support.mpr h)

def shape (x : Coarse G R) (i : T.Free) := (atFree p ha i).val x isUnit_one
def normal (x : Coarse G R) (i : T.Node) := (atNode p ha i).val x isUnit_one

theorem shape_complex (x : Coarse G ℂ) :
    shape p ha x = (T.recover (Curves.retain p x.curve)).1 := by
  funext i
  rw [shape,atFree,Formula.read_complex]
  change _ = value ((Curves.retain p x.curve).coords _ _ _)
  rw [Curves.retain_coords]

theorem normal_complex (x : Coarse G ℂ) :
    normal p ha x = T.normals (Curves.retain p x.curve) := by
  funext i
  rw [normal,atNode,Formula.read_complex]
  change _ = value ((Curves.retain p x.curve).coords _ _ _)
  rw [Curves.retain_coords]

theorem shape_push (x : Coarse G R) (f : R →+* S) :
    f ∘ shape p ha x = shape p ha (x.push f) :=
  funext fun i => (atFree p ha i).map f x isUnit_one

theorem normal_push (x : Coarse G R) (f : R →+* S) :
    f ∘ normal p ha x = normal p ha (x.push f) :=
  funext fun i => (atNode p ha i).map f x isUnit_one

theorem admissible (x : Coarse G R) :
    IsUnit (denominator (shape p ha x) (normal p ha x)) := by
  obtain ⟨A,_,_,d,u,f,rfl⟩ := x.generic
  rw [← shape_push,← normal_push,← denominator_map]
  apply IsUnit.map
  apply d.unit
  intro g
  rw [denominator_map,shape_push,normal_push,shape_complex,normal_complex]
  exact (Coarse.fromCurve _ (locus p ha (u.push g).curve_mem)).admissible

def keep (x : Coarse G R) : Coarse T R :=
  ⟨shape p ha x,normal p ha x,admissible p ha x⟩

theorem keep_push (x : Coarse G R) (f : R →+* S) :
    (keep p ha x).push f = keep p ha (x.push f) :=
  Coarse.ext (shape_push p ha x f) (normal_push p ha x f)

theorem keep_complex (x : Coarse G ℂ) :
    (keep p ha x).curve = Curves.retain p x.curve := by
  have e : keep p ha x = Coarse.fromCurve _ (locus p ha x.curve_mem) :=
    Coarse.ext (shape_complex p ha x) (normal_complex p ha x)
  rw [e,Coarse.curve_fromCurve]

theorem keep_common (b : Curves.retain p G'.classOf = T'.classOf)
    {x : Coarse G R} {y : Coarse G' R} (h : x.Common y) :
    (keep p ha x).Common (keep p b y) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨A,_,_,d,z,hz,f,rfl⟩ := Test.specialize u
  rw [← Coarse.move_map f z hz,← keep_push,← keep_push]
  apply Coarse.Common.push
  apply detected_common d
  intro g
  rw [keep_push,keep_push,Coarse.Common.complex,keep_complex,keep_complex,
    Coarse.move_map,Coarse.move_complex]

end Retain

end Sew

end LeanK6.Divisibility.RootAlgebra
end
