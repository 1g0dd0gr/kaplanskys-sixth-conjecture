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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Geometry
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductDescent
public import LeanK6.Moduli.Stacks.StacksOverSchemes.SumPoints

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

structure Stack where
  X : StackOnSite.{u,v} etaleTopology
  geo : Geometry X.space

namespace Stack

variable (A D Z : Stack.{u,v})

abbrev points := A.X.space.fiber ℂ

abbrev dm : SmoothProperMetricStack := A.geo.dm

abbrev Orb := A.dm.Orb

abbrev part (i : A.geo.I) := A.dm.part i

abbrev chart (i : A.geo.I) : Chart (A.part i) A.X.space := (A.geo.chart i).chart

def evaluate : A.dm.atlas.Obj ⥤ A.points :=
  SumPoints.points A.part A.chart

def equivalence : A.dm.atlas.Obj ≌ A.points :=
  SumPoints.equivalence A.part A.chart A.geo.disjoint (A.geo.covers.onto A.X.coherent)

theorem points_equivalence : A.evaluate.IsEquivalence :=
  SumPoints.isEquivalence A.part A.chart A.geo.disjoint (A.geo.covers.onto A.X.coherent)

abbrev Map := Pseudofunctor.StrongTrans (A.X.product D.X).F Z.X.F

def onAlgebras (f : Map A D Z) : PairMap A.X.space D.X.space Z.X.space := A.X.pairMap D.X Z.X f

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
