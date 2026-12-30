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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.OrderedMarkings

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

variable {A D D₁ Z : PositiveFormStack.{u,v}} (f : Map A D Z) (g : Map A D₁ Z)
    (E : System Z) (ss : E.Semisimple) (a : E.H)
    {d d' : D.points} (γ : D.stack.Path d d') {e : D₁.points}
    {σ : Z.stack.ComplexOrb ⥤ Z.stack.ComplexOrb} (α : atPoint f d' ⟶ atPoint g e ⋙ σ)
    (P : (E.pull σ).Flat E) (hP : P.pushH (E.pullH σ a) = a)

include hP

theorem identify :
    pullback g E (harmonic E ss a) e =
      applyFlat (E.identify α P) (applyFlat (parallel f E γ) (pullback f E (harmonic E ss a) d)) := by
  rw [← lemma_4_1 f E ss _ ⟨a,rfl⟩ γ]
  exact (representatives A).transport E a (semisimple f E ss d') (semisimple g E ss e)
    (canonical f E ss d' a) (canonical g E ss e a) (E.identify α P) (E.identify_class α P a hP)

end PositiveFormStack.Points


end LeanK6.Divisibility.Algebraic.Fibered
end
