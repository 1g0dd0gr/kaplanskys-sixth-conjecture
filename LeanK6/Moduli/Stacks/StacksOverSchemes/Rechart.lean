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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ChangeBase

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

open StackOnSite
variable {A Z : PositiveFormStack.{u,v}} (h : A.X = Z.X)

def rechart : Map A A Z := forgetTo h A.X

namespace Points

variable (d : A.points)

abbrev changeAtlas : A.stack.ComplexOrb ⥤ Z.stack.ComplexOrb :=
  atPoint (rechart h) d

theorem rechart_point (x : A.points) : value (rechart h) x d = copyPoint h x :=
  forgetTo_point h A.X x d

theorem rechart_differential (x : A.points) (u : A.tangent x) :
    (rechart_point h d x ▸ differential (rechart h) x d u : Z.tangent (copyPoint h x)) =
      copyJet h x u :=
  forgetTo_jet h A.X x d u (Deformation.zero d)

variable (E : System Z) (ss : E.Semisimple) (a : E.H)

include ss in
theorem rechart_semisimple : (E.pull (changeAtlas h d)).Semisimple :=
  semisimple (rechart h) E ss d

theorem harmonic_rechart (x : A.points) (u : A.tangent x) :
    evaluate (E.pull (changeAtlas h d))
      (harmonic _ (rechart_semisimple h d E ss) (E.pullH (changeAtlas h d) a)) x u =
    evaluate E (harmonic E ss a) (value (rechart h) x d) (differential (rechart h) x d u) := by
  exact congrFun (congrFun (canonical (rechart h) E ss d a).symm x) u

theorem evaluate_eqToHom {x y : Z.points} (e : x = y) (ω : Form Z E) (u : Z.tangent x) :
    E.parallel (Z.stack.complexPoints.map (eqToHom e)) (evaluate E ω x u) =
      evaluate E ω y (e ▸ u) := by
  subst y
  rw [eqToHom_refl,CategoryTheory.Functor.map_id]
  exact (congrArg (E.parallel (𝟙 _)) (E.id _ (evaluate E ω x u)).symm).trans
    (E.parallel_T _ _)

end Points
end PositiveFormStack

end LeanK6.Divisibility.Algebraic.Fibered
end
