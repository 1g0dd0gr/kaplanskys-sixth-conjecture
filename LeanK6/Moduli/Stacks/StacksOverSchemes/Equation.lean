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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Differential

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

variable {A D Z : PositiveFormStack.{u,v}} (f : Map A D Z) {E : LocalSystem Z.Orb}
    (ss : E.Semisimple) (ω : Z.OneForm E) (hω : Z.Canonical E ss ω)

def pull (x : A.points) (d : D.points) (u : A.tangent x) :
    E.fiber (Z.stack.asVertex.obj (Stack.stackValue (asMap f) x d)) :=
  Z.evalJet ω _ (differential f x d u)

include hω

theorem pull_coordinates (x : A.points) (d : D.points) (v : A.stack.Tangent x) :
    pull f ω x d (A.tangentCoordinates x v) = Stack.pullAt (asMap f) E ω d x v := by
  obtain ⟨g,h⟩ := has_germ f x d
  unfold pull
  rw [differential_on_chart f x d g h v,Z.evalJet_exchange (asMap f) ω x d]
  exact congrArg (E.parallel (Stack.compareAt (asMap f) x d))
    ((Stack.present (asMap f)).on_lift E ss ω hω (A.liftIndex x) (D.liftIndex d)
      (A.liftPoint x) (D.liftPoint d) g h v).symm

theorem equation_4_1 {d d' : D.points} (γ : D.stack.Path d d') (x : A.points) (u : A.tangent x) :
    pull f ω x d' u = E.parallel (Stack.imagePath (asMap f) x γ) (pull f ω x d u) := by
  obtain ⟨v,rfl⟩ := (A.tangentCoordinates x).surjective u
  rw [pull_coordinates f ss ω hω,pull_coordinates f ss ω hω]
  exact lemma_4_1_at f E ss ω hω γ x v

theorem automorphism_at {d : D.points} (g : d ⟶ d) (x : A.points) (u : A.tangent x) :
    E.parallel (Z.stack.asVertex.map (Stack.stackArrow (asMap f) (𝟙 x) g)) (pull f ω x d u) =
      pull f ω x d u := by
  rw [← Stack.imagePath_arrow]
  exact (equation_4_1 f ss ω hω (D.stack.asVertex.map g) x u).symm

end PositiveFormStack


end LeanK6.Divisibility.Algebraic.Fibered
end
