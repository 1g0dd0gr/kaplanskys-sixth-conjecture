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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.AllPoints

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

def asVertex (T : Stack.{u,v}) : T.points ⥤ T.Orb :=
  T.equivalence.inverse ⋙ T.dm.atlas.chartChange

abbrev Path (T : Stack.{u,v}) (d d' : T.points) :=
  T.asVertex.obj d ⟶ T.asVertex.obj d'

def inertiaAt (T : Stack.{u,v}) (d : T.points) :
    (d ⟶ d) ≃* (T.equivalence.inverse.obj d ⟶ T.equivalence.inverse.obj d) :=
  SumPoints.inertiaAt T.part T.chart T.geo.disjoint (T.geo.covers.onto T.X.coherent) d

theorem inertia_path (T : Stack.{u,v}) {d : T.points} (g : d ⟶ d) :
    T.asVertex.map g = T.dm.atlas.jump (T.inertiaAt d g) := rfl

theorem path_image (x : A.points) {d e : D.points} (u : d ⟶ e) :
    (trajectory f (D.asVertex.map u)).app (A.asVertex.obj x) =
      Z.dm.atlas.jump (valueMap f (𝟙 (A.equivalence.inverse.obj x)) (D.equivalence.inverse.map u)) :=
  arrow f _ _

def stackValue (x : A.points) (d : D.points) : Z.points :=
  (f.app (Diagram.atRing ℂ)).toFunctor.obj (x,d)

def stackArrow {x y : A.points} {d e : D.points} (g : x ⟶ y) (h : d ⟶ e) :
    stackValue f x d ⟶ stackValue f y e :=
  (f.app (Diagram.atRing ℂ)).toFunctor.map (g ×ₘ h)

def identifies (x : A.points) (d : D.points) :
    Z.evaluate.obj (value f (A.equivalence.inverse.obj x) (D.equivalence.inverse.obj d)) ⟶
      stackValue f x d :=
  (agrees f).hom.app (A.equivalence.inverse.obj x,D.equivalence.inverse.obj d) ≫
    stackArrow f (A.equivalence.counitIso.hom.app x) (D.equivalence.counitIso.hom.app d)

theorem identifies_natural {x y : A.points} {d e : D.points} (g : x ⟶ y) (h : d ⟶ e) :
    Z.evaluate.map (valueMap f (A.equivalence.inverse.map g) (D.equivalence.inverse.map h)) ≫
      identifies f y e = identifies f x d ≫ stackArrow f g h := by
  have u := (agrees f).hom.naturality (A.equivalence.inverse.map g ×ₘ D.equivalence.inverse.map h)
  simp only [CategoryTheory.Functor.comp_map] at u
  unfold identifies stackArrow
  erw [← Category.assoc,u]
  simp only [Category.assoc,← CategoryTheory.Functor.map_comp]
  congr 2
  exact Prod.ext (A.equivalence.counitIso.hom.naturality g)
    (D.equivalence.counitIso.hom.naturality h)

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
