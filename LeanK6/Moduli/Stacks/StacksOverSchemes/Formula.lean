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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SmoothProperStacks
public import LeanK6.Moduli.Stacks.StacksOverSchemes.PointForm
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Identify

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

abbrev asMap : Stack.Map A.stack D.stack Z.stack := f

abbrev slice (d : D.Orb) : A.Orb ⥤ Z.Orb := Stack.slice (asMap f) d

abbrev OneForm (Z : PositiveFormStack.{u,v}) (E : LocalSystem Z.Orb) := Z.stack.OneForm E

abbrev Canonical (Z : PositiveFormStack.{u,v}) (E : LocalSystem Z.Orb) (ss : E.Semisimple)
    (ω : Z.OneForm E) := Z.stack.Canonical E ss ω

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (ω : Z.OneForm E)
    (hω : Z.Canonical E ss ω) {d d' : D.Orb} (γ : d ⟶ d')

abbrev transport : (E.pull (slice f d)).Flat (E.pull (slice f d')) :=
  Stack.parallel (asMap f) E γ

abbrev pullback (d : D.Orb) := Stack.pullback (asMap f) E ω d

theorem transport_iso :
    ∃ Q : (E.pull (slice f d')).Flat (E.pull (slice f d)),
      (∀ x v, Q.app x ((transport f E γ).app x v) = v) ∧
      (∀ x v, (transport f E γ).app x (Q.app x v) = v) :=
  ⟨Stack.inverse (asMap f) E γ,Stack.flat_iso (asMap f) E γ⟩

include hω

theorem lemma_4_1 :
    pullback f E ω d' = A.stack.dm.transport (transport f E γ) (pullback f E ω d) :=
  Stack.lemma_4_1 (asMap f) E ss ω hω γ

theorem lemma_4_1_at {d d' : D.points} (γ : D.stack.Path d d') (x : A.points)
    (v : A.stack.Tangent x) :
    Stack.pullAt (asMap f) E ω d' x v =
      E.parallel (Stack.imagePath (asMap f) x γ) (Stack.pullAt (asMap f) E ω d x v) :=
  Stack.lemma_4_1_at (asMap f) E ss ω hω γ x v

theorem automorphism {d : D.points} (g : d ⟶ d) (x : A.points) (v : A.stack.Tangent x) :
    E.parallel (Z.stack.asVertex.map (Stack.stackArrow (asMap f) (𝟙 x) g))
      (Stack.pullAt (asMap f) E ω d x v) = Stack.pullAt (asMap f) E ω d x v :=
  Stack.automorphism (asMap f) E ss ω hω g x v

end PositiveFormStack


end LeanK6.Divisibility.Algebraic.Fibered
end
