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

public import LeanK6.Moduli.RootStacks.Rotations.TurnSheets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 227000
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


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod
open Orbifold CategoryTheory.Functor

def pairSquare (r : ℕ) [NeZero r] :
    total r ⋙ raw 3 r ≅ ((raw 3 r).prod (raw 3 r)) ⋙ (family r).induced := by
  letI : LocallyPathConnectedSpace (Bundled.presentation 3 r).atlas.Obj :=
    ChartMaps.locally ((curves 3 r).dm.normal ())
  exact Composite.across (projected 3 r) (projected 3 r) (projected 3 r) (family r)
    (localPair r).localMap (chartComparison r)

def orbitSquare (r : ℕ) [NeZero r] :
    orbit r ⋙ raw 3 r ≅ raw 3 r ⋙ (analytic r).induced :=
  isoWhiskerLeft ((𝟭 _).prod' (𝟭 _)) ((pairSquare r) ≪≫
    isoWhiskerLeft ((raw 3 r).prod (raw 3 r)) (spreadIso (analytic r)))

def curveSquare (r : ℕ) [NeZero r] :
    orbit r ⋙ (toCurveAtlas 3 r).functor ≅ (toCurveAtlas 3 r).functor ⋙ (analytic r).induced :=
  isoWhiskerLeft (orbit r) (alignment 3 r).symm ≪≫ orbitSquare r ≪≫
    isoWhiskerRight (alignment 3 r) (analytic r).induced

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
