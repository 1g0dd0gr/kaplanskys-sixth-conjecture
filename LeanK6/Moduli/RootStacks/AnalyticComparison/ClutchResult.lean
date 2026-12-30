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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchSheets
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchOrbit
public import LeanK6.Moduli.RootStacks.Equations.SewComparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

open Orbifold CategoryTheory.Functor

abbrev raw (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  (toPart m r).functor ⋙ (projected m r).induced

def alignment (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    raw m r ≅ (toCurveAtlas m r).functor :=
  isoWhiskerLeft (toPart m r).functor (projectionIso m r)

def fromSheets (r : ℕ) [NeZero r] :
    total J r ⋙ raw n r ≅
      ((raw t r).prod (raw s r)) ⋙ (Sew.family J r).induced := by
  letI : LocallyPathConnectedSpace (Bundled.presentation t r).atlas.Obj :=
    ChartMaps.locally ((curves t r).dm.normal ())
  letI : LocallyPathConnectedSpace (Bundled.presentation s r).atlas.Obj :=
    ChartMaps.locally ((curves s r).dm.normal ())
  exact Composite.across (projected t r) (projected s r) (projected n r) (Sew.family J r)
    (localModel J r).localMap (chartComparison J r)

def curveSquare (r : ℕ) [NeZero r] :
    total J r ⋙ (toCurveAtlas n r).functor ≅
      ((toCurveAtlas t r).functor.prod (toCurveAtlas s r).functor) ⋙ (Sew.family J r).induced :=
  isoWhiskerLeft (total J r) (alignment n r).symm ≪≫ fromSheets J r ≪≫
    isoWhiskerRight (NatIso.prod (alignment t r) (alignment s r)) (Sew.family J r).induced

def square (r : ℕ) [NeZero r] :
    total J r ⋙ (toRoots n r).functor ≅
      ((toRoots t r).functor.prod (toRoots s r).functor) ⋙ (rootClutch J r).induced :=
  isoWhiskerRight (curveSquare J r) RootSpace.fromCurves ≪≫
    isoWhiskerLeft ((toCurveAtlas t r).functor.prod (toCurveAtlas s r).functor)
      (Sew.rootComparison J r)

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
