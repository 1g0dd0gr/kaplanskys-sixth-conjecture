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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v

namespace Stack
open Orbifold
open scoped CategoryTheory.Prod Classical

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

def mapPath {x y : A.points} {d e : D.points} (p : A.Path x y) (q : D.Path d e) :
    Z.Path (stackValue f x d) (stackValue f y e) :=
  inv (compareAt f x d) ≫ (slice f (D.asVertex.obj d)).map p ≫
    (trajectory f q).app (A.asVertex.obj y) ≫ compareAt f y e

theorem mapPath_vertical (x : A.points) {d e : D.points} (q : D.Path d e) :
    mapPath f (x := x) (y := x) (𝟙 _) q = imagePath f x q := by
  rw [mapPath,CategoryTheory.Functor.map_id,Category.id_comp,imagePath]

theorem mapPath_comp {x y z : A.points} {d e b : D.points}
    (p : A.Path x y) (q : D.Path d e) (r : A.Path y z) (s : D.Path e b) :
    mapPath f (p ≫ r) (q ≫ s) = mapPath f p q ≫ mapPath f r s := by
  have h : trajectory f (q ≫ s) = trajectory f q ≫ trajectory f s :=
    (present f).family.map_comp q s
  simp only [mapPath,h,CategoryTheory.Functor.map_comp,NatTrans.comp_app,
    Category.assoc,IsIso.hom_inv_id_assoc,(trajectory f q).naturality_assoc]

def complexMap : A.ComplexOrb × D.ComplexOrb ⥤ Z.ComplexOrb where
  obj z := Z.complexPoints.obj (stackValue f (A.toPoint z.1) (D.toPoint z.2))
  map {x y} p := Z.complexPath (mapPath f (x := A.toPoint x.1) (y := A.toPoint y.1)
    (d := D.toPoint x.2) (e := D.toPoint y.2) p.1 p.2)
  map_id x := (mapPath_vertical f (A.toPoint x.1)
    (d := D.toPoint x.2) (e := D.toPoint x.2) (𝟙 _)).trans (imagePath_refl f _ _)
  map_comp {x y z} p q := mapPath_comp f (x := A.toPoint x.1) (y := A.toPoint y.1)
    (z := A.toPoint z.1) (d := D.toPoint x.2) (e := D.toPoint y.2) (b := D.toPoint z.2)
    p.1 p.2 q.1 q.2

theorem complexMap_obj (x : A.points) (d : D.points) :
    (complexMap f).obj (A.complexPoints.obj x,D.complexPoints.obj d) =
      Z.complexPoints.obj (stackValue f x d) := rfl

theorem complexMap_vertical (x : A.points) {d e : D.points} (q : D.Path d e) :
    (complexMap f).map (𝟙 (A.complexPoints.obj x) ×ₘ D.complexPath q) =
      Z.complexPath (imagePath f x q) :=
  mapPath_vertical f x q

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
