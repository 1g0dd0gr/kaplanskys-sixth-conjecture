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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Derivative
public import LeanK6.Moduli.Stacks.Presentations.Projected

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

namespace PositiveFormStack
open Orbifold

variable {A D Z : PositiveFormStack.{u,v}} (f : Map A D Z)

def differential (x : A.points) (d : D.points) (v : A.tangent x) :
    Z.tangent (Stack.stackValue (asMap f) x d) :=
  (A.stack.onAlgebras D.stack Z.stack (asMap f)).pushJet v (Deformation.zero d)

variable (x : A.points) (d : D.points)

abbrev localMap :=
  (Stack.present (asMap f)).alg (A.liftIndex x) (D.liftIndex d)

abbrev component :=
  (Stack.present (asMap f)).target (A.liftIndex x) (D.liftIndex d)

abbrev germ :=
  (localMap f x d).LocalGerm (A.metric (A.liftIndex x)) (Z.metric (component f x d))
    (A.liftPoint x) (D.liftPoint d)

theorem has_germ : ∃ g : germ f x d, g.Anchored :=
  (localMap f x d).anchored_germ (A.metric (A.liftIndex x)).analytic
    (Z.metric (component f x d)).analytic
    ((D.part _).atlas.vertex (D.liftPoint d)) ((A.part _).atlas.vertex (A.liftPoint x))

theorem differential_on_chart (g : germ f x d) (h : g.Anchored) (v : A.stack.Tangent x) :
    let z := Stack.value (asMap f) (A.stack.equivalence.inverse.obj x) (D.stack.equivalence.inverse.obj d)
    differential f x d (A.tangentCoordinates x v) =
      (Z.rep z.1).chart.deform (Stack.identifies (asMap f) x d)
        ((Z.metric z.1).jetEquiv z.2 (fderiv ℂ g.φ 0 v)) :=
  (A.stack.onAlgebras D.stack Z.stack (asMap f)).derivative
    (A.stack.chart (A.liftIndex x)) (D.stack.chart (D.liftIndex d)) (Z.stack.chart (component f x d))
    (Stack.model (asMap f) (A.liftIndex x) (D.liftIndex d)).cover
    (A.metric (A.liftIndex x)) (Z.metric (component f x d)) (A.liftPoint x) (D.liftPoint d)
    (A.liftIso x) (D.liftIso d) g h v

end PositiveFormStack


end LeanK6.Divisibility.Algebraic.Fibered
end
