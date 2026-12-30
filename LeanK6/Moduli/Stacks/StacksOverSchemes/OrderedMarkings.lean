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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.PullbackForm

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

variable {A D Z : PositiveFormStack.{u,v}} (f : Map A D Z) (E : System Z)
    (ss : E.Semisimple) (ω : Form Z E) (hω : Canonical E ss ω) {d d' : D.points}
    (γ : D.stack.Path d d')

include hω

theorem lemma_4_1_forms :
    pullForm f E ss ω hω d' =
      A.stack.dm.coefficientMap (onAtlas (parallel f E γ)) (pullForm f E ss ω hω d) := by
  obtain ⟨a,rfl⟩ := hω
  rw [pullForm_lift, pullForm_lift]
  exact ((family f).transport E ss a (D.stack.complexPath γ)).2.2

theorem lemma_4_1 :
    pullback f E ω d' = applyFlat (parallel f E γ) (pullback f E ω d) := by
  have h := (eq_coefficientMap_iff _ _ _).mp (lemma_4_1_forms f E ss ω hω γ)
  rwa [pullForm_evaluate,pullForm_evaluate] at h

theorem along (x : A.points) (u : A.tangent x) :
    pullback f E ω d' x u =
      E.parallel ((Stack.complexMap (asMap f)).map
        (𝟙 (A.stack.complexPoints.obj x) ×ₘ D.stack.complexPath γ))
          (pullback f E ω d x u) := by
  rw [lemma_4_1 f E ss ω hω γ]
  exact parallel_at f E γ x _

theorem automorphism (g : d ⟶ d) (x : A.points) (u : A.tangent x) :
    E.parallel (Z.stack.complexPoints.map (Stack.stackArrow (asMap f) (𝟙 x) g))
      (pullback f E ω d x u) = pullback f E ω d x u := by
  have h := along f E ss ω hω (D.stack.asVertex.map g) x u
  rw [Stack.complexMap_vertical,Stack.imagePath_arrow] at h
  exact h.symm

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
