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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Point
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Laws
public import LeanK6.Moduli.Stacks.Presentations.Automorphism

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

variable {A D B : Presentation}

def pointMap (f : Morphism A D B) : A.Obj × D.Obj ⥤ B.Obj where
  obj x := f.value x.1 x.2
  map {x y} r := f.arrow (f.mem x) (f.mem y) r
  map_id x := f.unit (f.mem x)
  map_comp {x y z} r t := f.comp (f.mem x) (f.mem y) (f.mem z) r t

namespace PairMap

variable {X Y Z : Space.{u,v}} (F : PairMap X Y Z)
    (a : Chart A X) (b : Chart D Y)

def arrowAt {x y : (A.U.prod D.U).C} (r : A.R.C) (s : D.R.C)
    (h : Affine.pair (A.s.map r) (D.s.map s) = x)
    (k : Affine.pair (A.t.map r) (D.t.map s) = y) :
    (F.pair a.atlas b.atlas).obj x ⟶ (F.pair a.atlas b.atlas).obj y :=
  (F.map ℂ).map (a.decode r (congrArg Affine.left h) (congrArg Affine.left k) ×ₘ
    b.decode s (congrArg Affine.right h) (congrArg Affine.right k))

theorem change_point {x y x' y' : (A.U.prod D.U).C}
    (r : A.R.C) (s : D.R.C)
    (h : Affine.pair (A.s.map r) (D.s.map s) = x)
    (k : Affine.pair (A.t.map r) (D.t.map s) = y)
    (l : x = x') (m : y = y') :
    F.arrowAt a b r s h k ≫ eqToHom (congrArg (F.pair a.atlas b.atlas).obj m) =
      eqToHom (congrArg (F.pair a.atlas b.atlas).obj l) ≫
        F.arrowAt a b r s (h.trans l) (k.trans m) := by
  subst x' y'
  simp

variable (c : Chart B Z) (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))

abbrev chosen (x : A.Obj × D.Obj) : R.W.C :=
  let f := F.present a b c R
  f.sectionAt x ⟨x,f.mem x⟩

theorem chosen_eq (x : A.Obj × D.Obj) :
    R.p.map (F.chosen a b c R x) = Morphism.base A D x :=
  (F.present a b c R).section_eq ((F.present a b c R).mem x)

def relate (x : A.Obj × D.Obj) :
    (pointMap (F.present a b c R) ⋙ c.points).obj x ⟶
      (a.points.prod b.points ⋙ F.map ℂ).obj x :=
  R.iso.app (F.chosen a b c R x) ≫
    eqToHom (congrArg (F.pair a.atlas b.atlas).obj (F.chosen_eq a b c R x))

def refined {x y : A.Obj × D.Obj} (r : x ⟶ y) : RefinedArrow A D R.p ℂ :=
  let f := F.present a b c R
  ⟨F.chosen a b c R x,F.chosen a b c R y,A.raw r.1,D.raw r.2,
    f.start (f.mem x) r,f.stop (f.mem y) r⟩

theorem point_map {x y : A.Obj × D.Obj} (r : x ⟶ y) :
    (pointMap (F.present a b c R) ⋙ c.points).map r =
      R.iso.conjugate (u:=F.chosen a b c R x) (v:=F.chosen a b c R y)
        (F.image a b c R (F.refined a b c R r)) := by
  let f := F.present a b c R
  apply c.encode_injective
  exact (c.encode_decode _ (B.raw_s ((pointMap f).map r)) (B.raw_t ((pointMap f).map r))).trans
    (F.present_arrow a b c R (F.refined a b c R r))

theorem square_at {x y : A.Obj × D.Obj} (r : x ⟶ y) :
    F.image a b c R (F.refined a b c R r) ≫
        eqToHom (congrArg (F.pair a.atlas b.atlas).obj (F.chosen_eq a b c R y)) =
      eqToHom (congrArg (F.pair a.atlas b.atlas).obj (F.chosen_eq a b c R x)) ≫
        (a.points.prod b.points ⋙ F.map ℂ).map r :=
  F.change_point a b _ _ (F.refined a b c R r).source (F.refined a b c R r).target
    (F.chosen_eq a b c R x) (F.chosen_eq a b c R y)

def onPoints :
    pointMap (F.present a b c R) ⋙ c.points ≅ a.points.prod b.points ⋙ F.map ℂ :=
  NatIso.ofComponents (fun x => asIso (F.relate a b c R x)) (by
    intro x y r
    change _ ≫ F.relate a b c R y = F.relate a b c R x ≫ _
    rw [F.point_map,Lift.conjugate,relate,relate]
    simp only [Category.assoc,IsIso.inv_hom_id_assoc,F.square_at])

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end
