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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.PointForm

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

variable (T : Stack.{u,v})

def ComplexOrb := T.points

def toPoint : T.ComplexOrb ≃ T.points := Equiv.refl _

instance : Groupoid.{0} T.ComplexOrb where
  Hom x y := T.Path (T.toPoint x) (T.toPoint y)
  id x := 𝟙 (T.asVertex.obj (T.toPoint x))
  comp g h := g ≫ h
  id_comp g := Category.id_comp g
  comp_id g := Category.comp_id g
  assoc g h i := Category.assoc g h i
  inv g := Groupoid.inv g
  inv_comp g := Groupoid.inv_comp g
  comp_inv g := Groupoid.comp_inv g

def complexPoints : T.points ⥤ T.ComplexOrb where
  obj := T.toPoint.symm
  map g := T.asVertex.map g
  map_id x := T.asVertex.map_id x
  map_comp g h := T.asVertex.map_comp g h

def complexPath {x y : T.points} (γ : T.Path x y) :
    T.complexPoints.obj x ⟶ T.complexPoints.obj y := γ

def toOrb : T.ComplexOrb ⥤ T.Orb where
  obj x := T.asVertex.obj (T.toPoint x)
  map g := g
  map_id _ := rfl
  map_comp _ _ := rfl

theorem complexPoints_toOrb : T.complexPoints ⋙ T.toOrb = T.asVertex := rfl

theorem toOrb_path {x y : T.points} (γ : T.Path x y) :
    T.toOrb.map (T.complexPath γ) = γ := rfl

instance : T.toOrb.IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun g => ⟨g,rfl⟩⟩
  essSurj := ⟨fun z =>
    let x := T.dm.atlas.point z
    ⟨T.complexPoints.obj (T.evaluate.obj x),
      ⟨(asIso (T.dm.atlas.jump (T.equivalence.unitIso.hom.app x))).symm⟩⟩⟩

def complexEquivalence : T.ComplexOrb ≌ T.Orb := T.toOrb.asEquivalence

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
