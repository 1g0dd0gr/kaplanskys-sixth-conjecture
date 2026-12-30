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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.GeometryChoiceObject

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open Topology Set Filter Orbifold.Coproduct

variable {X : Space.{u,v}}

namespace Geometry

variable (G H : Geometry X)

def reverse : H.dm.Orb ⥤ G.dm.Orb where
  obj y := (G.returnObject H y).obj
  map {x y} f := (G.change H).preimage
    ((G.returnObject H x).compare.hom ≫ f ≫ (G.returnObject H y).compare.inv)
  map_id x := by apply (G.change H).map_injective; simp
  map_comp f g := by apply (G.change H).map_injective; simp

def equivalence : G.dm.Orb ≌ H.dm.Orb where
  functor := G.change H
  inverse := G.reverse H
  unitIso := NatIso.ofComponents
    (fun x => ((G.change H).preimageIso (G.returnObject H ((G.change H).obj x)).compare).symm)
    (fun f => (G.change H).map_injective (by simp [reverse]))
  counitIso := NatIso.ofComponents (fun y => (G.returnObject H y).compare) (by simp [reverse])

theorem equivalence_part (i : G.I) :
    G.dm.includePart i ⋙ (G.equivalence H).functor =
      (G.partEquivalence H i).functor ⋙ H.dm.includePart (G.indexEquiv H i) :=
  G.change_part H i

theorem equivalence_index (x : G.dm.Orb) :
    H.component ((G.equivalence H).functor.obj x) = G.indexEquiv H (G.component x) :=
  G.change_index H x

theorem equivalence_inverse_index (y : H.dm.Orb) :
    G.component ((G.equivalence H).inverse.obj y) = (G.indexEquiv H).symm (H.component y) :=
  G.return_index H y

def equivalence_point (x : G.dm.Orb) :
    H.objectAt ((G.equivalence H).functor.obj x) ≅ G.objectAt x :=
  asIso (G.change_point H x)

def equivalence_inverse_point (y : H.dm.Orb) :
    G.objectAt ((G.equivalence H).inverse.obj y) ≅ H.objectAt y :=
  asIso (G.returnObject H y).point

end Geometry

end LeanK6.Divisibility.Algebraic.Fibered
end
