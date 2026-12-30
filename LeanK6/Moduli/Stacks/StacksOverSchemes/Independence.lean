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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.StackModification
public import LeanK6.Moduli.Stacks.Presentations.Endpoint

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

open Orbifold

variable (M N : Models f)

def compareModels : (fromModels f M).family ⟶ (fromModels f N).family :=
  change (Modification.identity (A.onAlgebras D Z f)) M N

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (ω : Z.OneForm E)
    (hω : Z.Canonical E ss ω) {d d' : D.Orb} (γ : d ⟶ d')

theorem model_parallel (x : A.Orb)
    (v : E.fiber (((fromModels f M).fiber d).obj x)) :
    (E.forward ((compareModels f M N).app d')).app x (((fromModels f M).parallel E γ).app x v) =
      ((fromModels f N).parallel E γ).app x ((E.forward ((compareModels f M N).app d)).app x v) :=
  (fromModels f M).comparison_parallel (fromModels f N) E (compareModels f M N) γ x v

include hω in
theorem model_form (d : D.Orb) :
    (fromModels f N).pullback E d ω =
      A.dm.transport (E.forward ((compareModels f M N).app d)) ((fromModels f M).pullback E d ω) :=
  (fromModels f M).endpoint (fromModels f N) E ss ω hω ((compareModels f M N).app d)

variable {f} {g : Map A D Z} (p : TwoCell f g)

theorem cell_parallel (x : A.Orb) (v : E.fiber ((slice f d).obj x)) :
    (E.forward ((induced p).app d')).app x ((parallel f E γ).app x v) =
      (parallel g E γ).app x ((E.forward ((induced p).app d)).app x v) :=
  (present f).comparison_parallel (present g) E (induced p) γ x v

include hω in
theorem cell_form (d : D.Orb) :
    pullback g E ω d =
      A.dm.transport (E.forward ((induced p).app d)) (pullback f E ω d) :=
  (present f).endpoint (present g) E ss ω hω ((induced p).app d)

include hω in
theorem along_cell :
    pullback g E ω d' =
      A.dm.transport (E.forward (trajectory f γ ≫ (induced p).app d')) (pullback f E ω d) :=
  (present f).endpoint (present g) E ss ω hω (trajectory f γ ≫ (induced p).app d')


end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
