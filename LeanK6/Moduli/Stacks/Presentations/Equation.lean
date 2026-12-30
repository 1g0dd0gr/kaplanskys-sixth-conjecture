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

public import LeanK6.Moduli.Stacks.Presentations.Slices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000

variable {A D Z : Presentation} (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z)
    (f : Morphism A D Z) (E : LocalSystem Z.atlas.Orb) (ss : E.Semisimple) (a : E.H)
    {d d' : D.atlas.Orb} (γ : d ⟶ d')

theorem lemma_4_1 :
    f.pullForm kA kD kZ E ss a d' =
      kA.normal.coefficientMap (f.parallel kA kD E γ) (f.pullForm kA kD kZ E ss a d) :=
  (f.regular kA kD kZ d).homotopy E ss a
    (f.regular kA kD kZ d') ((f.family kA kD).map γ)

theorem evaluate (x : A.atlas.Orb) (v : A.V) :
    (f.pullForm kA kD kZ E ss a d').val x v =
      E.parallel (((f.family kA kD).map γ).app x) ((f.pullForm kA kD kZ E ss a d).val x v) := by
  rw [lemma_4_1 kA kD kZ f E ss a γ]
  rfl

theorem NaturalMorphism.lemma_4_1 (F : NaturalMorphism A D Z) :
    F.toMorphism.pullForm kA kD kZ E ss a d' =
      kA.normal.coefficientMap (F.toMorphism.parallel kA kD E γ)
        (F.toMorphism.pullForm kA kD kZ E ss a d) :=
  Algebraic.lemma_4_1 kA kD kZ F.toMorphism E ss a γ

end LeanK6.Divisibility.Algebraic
end
