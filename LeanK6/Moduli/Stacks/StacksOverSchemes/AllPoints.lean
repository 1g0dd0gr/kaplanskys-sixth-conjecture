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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Lemma41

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

abbrev Obj (X : Stack.{u,v}) := X.dm.atlas.Obj

abbrev incl (X : Stack.{u,v}) (i : X.geo.I) : (X.part i).Obj ⥤ X.Obj :=
  SumPoints.inclusion X.part i

def action (i : A.geo.I) (j : D.geo.I) : (A.part i).Obj × (D.part j).Obj ⥤ Z.Obj :=
  pointMap ((present f).alg i j) ⋙ Z.incl (model f i j).k

def value (x : A.Obj) (d : D.Obj) : Z.Obj := (action f x.1 d.1).obj (x.2,d.2)

def valueMap {x y : A.Obj} {d e : D.Obj} (g : x ⟶ y) (h : d ⟶ e) :
    value f x d ⟶ value f y e := by
  cases g with
  | @mk i x y g =>
    cases h with
    | @mk j d e h => exact (action f i j).map (g ×ₘ h)

def onPoints : A.Obj × D.Obj ⥤ Z.Obj where
  obj z := value f z.1 z.2
  map r := valueMap f r.1 r.2
  map_id x := (action f x.1.1 x.2.1).map_id _
  map_comp := by
    rintro ⟨x,d⟩ ⟨y,e⟩ ⟨z,u⟩ ⟨g,h⟩ ⟨r,s⟩
    cases g with
    | @mk i x y g =>
      cases h with
      | @mk j d e h =>
        cases r with
        | mk r =>
          cases s with
          | mk s => exact (action f i j).map_comp (g ×ₘ h) (r ×ₘ s)

def agrees :
    onPoints f ⋙ Z.evaluate ≅ A.evaluate.prod D.evaluate ⋙ (f.app (Diagram.atRing ℂ)).toFunctor :=
  NatIso.ofComponents
    (fun x => (present_points f x.1.1 x.2.1).app (x.1.2,x.2.2)) (by
      rintro ⟨x,d⟩ ⟨y,e⟩ ⟨g,h⟩
      cases g with
      | @mk i x y g =>
        cases h with
        | @mk j d e h => exact (present_points f i j).hom.naturality (g ×ₘ h))

theorem object (x : A.Obj) (d : D.Obj) :
    (slice f (D.dm.atlas.vertex d)).obj (A.dm.atlas.vertex x) =
      Z.dm.atlas.vertex (value f x d) := rfl

theorem arrow (x : A.Obj) {d e : D.Obj} (h : d ⟶ e) :
    (trajectory f (D.dm.atlas.jump h)).app (A.dm.atlas.vertex x) =
      Z.dm.atlas.jump (valueMap f (𝟙 x) h) := by
  obtain ⟨i,x⟩ := x
  cases h with
  | @mk j d e h =>
    let k := (model f i j).k
    let V := (A.part i).atlas.vertex x
    let P := Orbifold.Coproduct.inclusion D.dm.charts j
    let Q := Orbifold.Coproduct.inclusion Z.dm.charts k
    let m := (present f).alg i j
    have t := (present f).on_path i ((D.part j).atlas.jump h) V
    have w := m.family_arrow (A.dm.metric i) (D.dm.metric j) h x
    exact (congrArg (fun u => ((present f).family.map u).app ((A.dm.includePart i).obj V))
      (P.map_jump h).symm).trans
      (t.trans ((congrArg Q.induced.map w).trans (Q.map_jump (m.act h x))))

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
