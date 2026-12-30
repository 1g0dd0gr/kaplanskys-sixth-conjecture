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

public import LeanK6.Moduli.RootStacks.Ratios.LinePower
public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Parameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line

variable {a b : TreeIndex m}

def plainPt (x : Slice (tree a) r S.unop) : Local m 1 S :=
  atlasPt x.unroot

theorem plainPt_base (x : Slice (tree a) r S.unop) :
    (read (plainPt x)).base = x.base := by
  exact (congrArg Slice.base (Bundled.chartObj_read (S:=S) a x.unroot)).trans x.unroot_base

theorem plainPt_pull (x : Slice (tree a) r S.unop) (f : T ⟶ S) :
    (read ((plainPt x).pull f)).base = (x.push f.unop.hom.toRingHom).base := by
  rw [read_pull,Slice.base_push,Slice.base_push,plainPt_base]

theorem plainPt_coord [NeZero r] (x : Slice (tree a) r S.unop) (k : Index m) :
    (read (plainPt x)).sectionVal k = x.sectionVal k ^ r := by
  rw [← Ordinary.sectionVal,plainPt_base]
  exact (x.frame.power k).symm.trans (one_mul _)

variable [Fact (2 ≤ m)]

theorem linear {C D : Tree m} {R : Type} [CommRing R] [Algebra ℂ R]
    {x : Slice C 1 R} {y : Slice D 1 R} (p : Slice.Arrow x y)
    {a : Coarse C R} {b : Coarse D R} (ea : x.base = a) (eb : y.base = b)
    (h : a.Common b) (k : Index m) : p.scale k = h.weight Fact.out k := by
  subst a b
  exact (pow_one _).symm.trans (p.linear k)

theorem plainPt_power {x : Slice (tree a) r S.unop} (f : T ⟶ S)
    {y : Slice (tree b) r T.unop} (p : Slice.Arrow (x.push f.unop.hom.toRingHom) y)
    (q : (plainPt x).pull f ⟶ plainPt y) (k : Index m) :
    localScale q k = p.scale k ^ r :=
  (linear (x:=read ((plainPt x).pull f)) (y:=read (plainPt y)) q
    (plainPt_pull x f) (plainPt_base y) p.base k).trans (p.linear k).symm

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
