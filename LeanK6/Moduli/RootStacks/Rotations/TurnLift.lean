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

public import LeanK6.Moduli.RootStacks.Rotations.TurnSquares

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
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

open Orbifold RootSpace CategoryTheory.Functor
open LeanK6.PeriodMaps.Harmonic

def carried (r : ℕ) [NeZero r] : (rootAtlas 3 r).Orb ⥤ (rootAtlas 3 r).Orb :=
  (toRoots 3 r).inverse ⋙ orbit r ⋙ (toRoots 3 r).functor

def comparedOnRoots (r : ℕ) [NeZero r] :
    rootModel h₃ ⋙ carried r ≅ Point.map (labelMove r) ⋙ rootModel h₃ :=
  let U := toCurveAtlas 3 r
  isoWhiskerRight (eqToIso (to_square (m:=3) (r:=r)))
    (U.inverse ⋙ orbit r ⋙ U.functor ⋙ fromCurves) ≪≫
  isoWhiskerLeft (realize 3 r ⋙ U.inverse)
    (isoWhiskerRight (curveSquare r) fromCurves) ≪≫
  isoWhiskerLeft (realize 3 r) (isoWhiskerRight U.counitIso ((analytic r).induced ⋙ fromCurves)) ≪≫
  isoWhiskerRight (modelComparison r) fromCurves ≪≫
  isoWhiskerLeft (Point.map (labelMove r)) (modelRootIso 3 r)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
