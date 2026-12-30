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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.IdentifiedForm
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Linearity
public import LeanK6.Moduli.Stacks.StacksOverSchemes.GeometryChoice
public import LeanK6.Moduli.Stacks.StacksOverSchemes.MetricValue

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

namespace PositiveFormStack.Points
open Orbifold

theorem full_statement {A D Z : PositiveFormStack.{u,v}} (f : Map A D Z)
    (E : System Z) (ss : E.Semisimple) (ω : Form Z E) (hω : Canonical E ss ω)
    {d d' : D.points} (γ : D.stack.Path d d') :
    ∃ P : (E.pull (atPoint f d)).Flat (E.pull (atPoint f d')),
      (∀ x v, P.app (A.stack.complexPoints.obj x) v =
        E.parallel ((Stack.complexMap (asMap f)).map
          (𝟙 (A.stack.complexPoints.obj x) ×ₘ D.stack.complexPath γ)) v) ∧
      (∃ Q : (E.pull (atPoint f d')).Flat (E.pull (atPoint f d)),
        (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v)) ∧
      (∀ c, IsPullback f E ω c (pullForm f E ss ω hω c) ∧
        Canonical _ (semisimple f E ss c) (pullForm f E ss ω hω c) ∧
        ∀ x v, pullback f E ω c x (A.tangentCoordinates x v) = pullbackAt f E ω c x v) ∧
      pullForm f E ss ω hω d' = A.stack.dm.coefficientMap (onAtlas P) (pullForm f E ss ω hω d) ∧
      pullback f E ω d' = applyFlat P (pullback f E ω d) :=
  ⟨parallel f E γ,parallel_at f E γ,flat_iso f E γ,
    fun c => ⟨pullForm_spec f E ss ω hω c,pullForm_canonical f E ss ω hω c,
      coordinates f E ss ω hω c⟩,
    lemma_4_1_forms f E ss ω hω γ,lemma_4_1 f E ss ω hω γ⟩

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
