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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Paths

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

def exchange (x : A.points) (d : D.points) :
    value f (A.equivalence.inverse.obj x) (D.equivalence.inverse.obj d) ⟶
      Z.equivalence.inverse.obj (stackValue f x d) :=
  Z.equivalence.unitIso.hom.app _ ≫ Z.equivalence.inverse.map (identifies f x d)

theorem square (x : A.points) {d e : D.points} (h : d ⟶ e) :
    valueMap f (𝟙 (A.equivalence.inverse.obj x)) (D.equivalence.inverse.map h) ≫
      exchange f x e =
      exchange f x d ≫ Z.equivalence.inverse.map (stackArrow f (𝟙 x) h) := by
  have s := identifies_natural f (𝟙 x) h
  rw [A.equivalence.inverse.map_id] at s
  let r := valueMap f (𝟙 (A.equivalence.inverse.obj x)) (D.equivalence.inverse.map h)
  have n : r ≫ Z.equivalence.unitIso.hom.app _ =
      Z.equivalence.unitIso.hom.app _ ≫ Z.equivalence.inverse.map (Z.evaluate.map r) :=
    Z.equivalence.unitIso.hom.naturality r
  unfold exchange
  rw [← Category.assoc,n,Category.assoc,Category.assoc,
      ← Z.equivalence.inverse.map_comp,← Z.equivalence.inverse.map_comp]
  exact congrArg (fun t => Z.equivalence.unitIso.hom.app _ ≫ Z.equivalence.inverse.map t) s

def compareAt (x : A.points) (d : D.points) :
    (slice f (D.asVertex.obj d)).obj (A.asVertex.obj x) ⟶ Z.asVertex.obj (stackValue f x d) :=
  Z.dm.atlas.jump (exchange f x d)

theorem trajectory_arrow (x : A.points) {d e : D.points} (h : d ⟶ e) :
    (trajectory f (D.asVertex.map h)).app (A.asVertex.obj x) ≫ compareAt f x e =
      compareAt f x d ≫ Z.asVertex.map (stackArrow f (𝟙 x) h) := by
  rw [path_image,compareAt,compareAt]
  change _ ≫ _ = _ ≫ Z.dm.atlas.jump (Z.equivalence.inverse.map _)
  rw [← Z.dm.atlas.jump_comp,← Z.dm.atlas.jump_comp,square]

def imagePath (x : A.points) {d e : D.points} (γ : D.Path d e) :
    Z.Path (stackValue f x d) (stackValue f x e) :=
  inv (compareAt f x d) ≫ (trajectory f γ).app (A.asVertex.obj x) ≫ compareAt f x e

theorem imagePath_arrow (x : A.points) {d e : D.points} (h : d ⟶ e) :
    imagePath f x (D.asVertex.map h) = Z.asVertex.map (stackArrow f (𝟙 x) h) := by
  rw [imagePath,trajectory_arrow,IsIso.inv_hom_id_assoc]

theorem imagePath_refl (x : A.points) (d : D.points) :
    imagePath f x (d:=d) (e:=d) (𝟙 _) = 𝟙 _ := by
  rw [← D.asVertex.map_id,imagePath_arrow,stackArrow]
  exact (congrArg Z.asVertex.map ((f.app (Diagram.atRing ℂ)).toFunctor.map_id (x,d))).trans
    (Z.asVertex.map_id _)

theorem imagePath_trans (x : A.points) {d e b : D.points} (γ : D.Path d e) (δ : D.Path e b) :
    imagePath f x (γ ≫ δ) = imagePath f x γ ≫ imagePath f x δ := by
  simp only [imagePath,trajectory,CategoryTheory.Functor.map_comp,NatTrans.comp_app,
    Category.assoc,IsIso.hom_inv_id_assoc]

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
