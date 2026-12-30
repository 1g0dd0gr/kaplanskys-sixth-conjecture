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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.OnPoints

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

variable {Z : PositiveFormStack.{u,v}} {E L : System Z} (P : E.Flat L) (s : E.Semisimple)
    (t : L.Semisimple) (a : E.H)

def onAtlas : (Z.stack.toAtlas E).Flat (Z.stack.toAtlas L) where
  app x := P.app (Z.stack.complexEquivalence.inverse.obj x)
  natural p v := P.natural (Z.stack.complexEquivalence.inverse.map p) v

theorem class_natural :
    classEquiv L (P.pushH a) =
      (onAtlas P).pushH (classEquiv E a) := by
  obtain ⟨b,rfl⟩ := E.class_surjective a
  rfl

theorem harmonic_natural :
    harmonic L t (P.pushH a) =
      Z.stack.dm.coefficientMap (onAtlas P)
        (harmonic E s a) := by
  rw [harmonic,class_natural]
  exact Z.stack.dm.natural _ (Z.stack.toAtlas_semisimple E s) _ _

theorem natural :
    evaluate L (harmonic L t (P.pushH a)) =
      applyFlat P (evaluate E (harmonic E s a)) := by
  rw [harmonic_natural P s t a]
  funext x u
  exact (P.natural (Z.stack.complexEquivalence.unitIso.hom.app (Z.stack.complexPoints.obj x))
    (Z.evalJet (harmonic E s a) x u)).symm


def representatives (A : PositiveFormStack.{u,v}) : CanonicalForms A.stack.ComplexOrb where
  Form := Fields A
  representative := fun M h c => evaluate M (harmonic M h c)
  push := fun p η => applyFlat p η
  natural := fun p h g b => natural p h g b

end PositiveFormStack.Points


end LeanK6.Divisibility.Algebraic.Fibered
end
