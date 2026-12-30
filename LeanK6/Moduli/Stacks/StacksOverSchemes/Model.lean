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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Stack
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ConnectedCover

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

namespace Stack

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

def sourceFamily (i : A.geo.I) (j : D.geo.I) :=
  (A.onAlgebras D Z f).pair (A.chart i).atlas (D.chart j).atlas

structure Model (f : Map A D Z) (i : A.geo.I) (j : D.geo.I) where
  k : Z.geo.I
  cover : Cover (Z.chart k).atlas (sourceFamily f i j) ((A.part i).dim + (D.part j).dim)

theorem exists_model (i : A.geo.I) (j : D.geo.I) : Nonempty (Model f i j) := by
  obtain ⟨k,⟨R⟩⟩ := (A.onAlgebras D Z f).connected_cover (A.chart i) (D.chart j) Z.geo
    (A.geo.inhabited i) (D.geo.inhabited j) (A.geo.connected i) (D.geo.connected j)
  exact ⟨k,R⟩

def model (i : A.geo.I) (j : D.geo.I) : Model f i j := (exists_model f i j).some

def present : SmoothProperMetricStack.Map A.dm D.dm Z.dm where
  target i j := (model f i j).k
  alg i j := (A.onAlgebras D Z f).present (A.chart i) (D.chart j)
    (Z.chart (model f i j).k) (model f i j).cover

def present_points (i : A.geo.I) (j : D.geo.I) :
    pointMap ((present f).alg i j) ⋙ (Z.chart (model f i j).k).points ≅
      (A.chart i).points.prod (D.chart j).points ⋙ (f.app (Diagram.atRing ℂ)).toFunctor :=
  (A.onAlgebras D Z f).onPoints _ _ _ (model f i j).cover

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
