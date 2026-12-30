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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbMap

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

open ChartMaps Uniformization

theorem horizontal_arrow {A D Z : Presentation} (m : Morphism A D Z)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) {x y : A.Obj} (g : x ⟶ y) (d : D.Obj) :
    (m.fiber kA kD (D.atlas.vertex d)).map (A.atlas.jump g) =
      Z.atlas.jump ((pointMap m).map (g ×ₘ 𝟙 d)) := by
  let : LocallyPathConnectedSpace A.atlas.Obj := locally kA.normal
  let : LocallyPathConnectedSpace D.atlas.Obj := locally kD.normal
  let F := (coordinate A.atlas D.atlas).left d
  change m.localMap.induced.map (F.induced.map (A.atlas.jump g)) = _
  rw [F.map_jump,m.localMap.map_jump]
  rfl

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

theorem slice_arrow {x y : A.Obj} (g : x ⟶ y) (d : D.Obj) :
    (slice f (D.dm.atlas.vertex d)).map (A.dm.atlas.jump g) =
      Z.dm.atlas.jump (valueMap f g (𝟙 d)) := by
  obtain ⟨j,d⟩ := d
  cases g with
  | @mk i x y g =>
    let k := (model f i j).k
    let V := (D.part j).atlas.vertex d
    let P := Orbifold.Coproduct.inclusion A.dm.charts i
    let Q := Orbifold.Coproduct.inclusion Z.dm.charts k
    let m := (present f).alg i j
    let H := (present f).fiber ((D.dm.includePart j).obj V)
    let J := (A.part i).atlas.jump g
    have t : H.map (P.induced.map J) =
        Q.induced.map ((m.fiber (A.dm.metric i) (D.dm.metric j) V).map J) :=
      (CategoryTheory.Functor.congr_hom ((present f).on_part i j V) J).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    have w := horizontal_arrow m (A.dm.metric i) (D.dm.metric j) g d
    exact (congrArg H.map (P.map_jump g).symm).trans
      (t.trans ((congrArg Q.induced.map w).trans (Q.map_jump ((pointMap m).map (g ×ₘ 𝟙 d)))))

theorem valueMap_pair {x y : A.Obj} {d e : D.Obj} (g : x ⟶ y) (h : d ⟶ e) :
    valueMap f g (𝟙 d) ≫ valueMap f (𝟙 y) h = valueMap f g h := by
  have a : (g ×ₘ 𝟙 d) ≫ (𝟙 y ×ₘ h) = g ×ₘ h :=
    Prod.ext (Category.comp_id g) (Category.id_comp h)
  exact ((onPoints f).map_comp (g ×ₘ 𝟙 d) (𝟙 y ×ₘ h)).symm.trans (congrArg (onPoints f).map a)

theorem exchange_natural {x y : A.points} {d e : D.points} (g : x ⟶ y) (h : d ⟶ e) :
    valueMap f (A.equivalence.inverse.map g) (D.equivalence.inverse.map h) ≫
      exchange f y e = exchange f x d ≫ Z.equivalence.inverse.map (stackArrow f g h) := by
  have s := identifies_natural f g h
  let r := valueMap f (A.equivalence.inverse.map g) (D.equivalence.inverse.map h)
  have n : r ≫ Z.equivalence.unitIso.hom.app _ =
      Z.equivalence.unitIso.hom.app _ ≫ Z.equivalence.inverse.map (Z.evaluate.map r) :=
    Z.equivalence.unitIso.hom.naturality r
  unfold exchange
  rw [← Category.assoc,n,Category.assoc,Category.assoc,
      ← Z.equivalence.inverse.map_comp,← Z.equivalence.inverse.map_comp]
  exact congrArg (fun t => Z.equivalence.unitIso.hom.app _ ≫ Z.equivalence.inverse.map t) s

theorem mapPath_arrow {x y : A.points} {d e : D.points} (g : x ⟶ y) (h : d ⟶ e) :
    mapPath f (A.asVertex.map g) (D.asVertex.map h) = Z.asVertex.map (stackArrow f g h) := by
  have t : (slice f (D.asVertex.obj d)).map (A.asVertex.map g) =
      Z.dm.atlas.jump (valueMap f (A.equivalence.inverse.map g) (𝟙 (D.equivalence.inverse.obj d))) :=
    slice_arrow f _ _
  rw [mapPath,t,path_image]
  unfold compareAt
  rw [← Category.assoc (Z.dm.atlas.jump _),← Z.dm.atlas.jump_comp,valueMap_pair,
    ← Z.dm.atlas.jump_comp,exchange_natural,Z.dm.atlas.jump_comp,IsIso.inv_hom_id_assoc]
  rfl

theorem complexMap_arrow {x y : A.points} {d e : D.points} (g : x ⟶ y) (h : d ⟶ e) :
    (complexMap f).map (A.complexPoints.map g ×ₘ D.complexPoints.map h) =
      Z.complexPoints.map (stackArrow f g h) :=
  mapPath_arrow f g h

theorem complexMap_points :
    A.complexPoints.prod D.complexPoints ⋙ complexMap f =
      (f.app (Diagram.atRing ℂ)).toFunctor ⋙ Z.complexPoints := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ r => ?_
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  exact complexMap_arrow f r.1 r.2

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
