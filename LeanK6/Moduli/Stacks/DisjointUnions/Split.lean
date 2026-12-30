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

public import LeanK6.Moduli.Stacks.DisjointUnions.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open CategoryTheory
open CategoryTheory.Sigma

variable {ι : Type} (A : ι → Atlas)

abbrev pts (i : ι) : C((A i).Obj, Obj A) :=
  Part.incl (fun j => (A j).Obj) i

def vertex : Obj A ⥤ Paths A :=
  CategoryTheory.Sigma.desc (C := fun i => (A i).Obj)
    fun i => (A i).chartChange ⋙ CategoryTheory.Sigma.incl (C := fun j => (A j).Orb) i

theorem path_tag {i j : ι} {x : (A i).Obj} {y : (A j).Obj}
    (p : Path.Homotopic.Quotient (pts A i x) (pts A j y)) : i = j :=
  Part.same_class p

def splitSegment {x y : Obj A} (p : Path.Homotopic.Quotient x y) :
    (vertex A).obj x ⟶ (vertex A).obj y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have h := path_tag A (x := x) (y := y) p
  subst j
  exact SigmaHom.mk ((A i).segment (Part.extract (X := fun k => (A k).Obj)
    (i := i) (x := x) (z := y) p))

variable {i : ι} {x y z : (A i).Obj}

theorem splitSegment_map (p : Path.Homotopic.Quotient x y) :
    splitSegment A (p.map (pts A i)) =
      SigmaHom.mk (C := fun j => (A j).Orb) (i := i) ((A i).segment p) := by
  change SigmaHom.mk (C := fun j => (A j).Orb) (i := i) ((A i).segment (Part.extract (X := fun k => (A k).Obj)
    (i := i) (x := x) (z := y) (p.map (pts A i)))) = _
  rw [Part.extract_map]

theorem path_lift (p : Path.Homotopic.Quotient (pts A i x) (pts A i y)) :
    ∃ q : Path.Homotopic.Quotient x y, q.map (pts A i) = p :=
  ⟨Part.extract p,Part.map_extract p⟩

theorem splitSegment_refl (x : Obj A) :
    splitSegment A (.refl x) = 𝟙 ((vertex A).obj x) := by
  rcases x with ⟨i,x⟩
  change splitSegment A ((Path.Homotopic.Quotient.refl x).map (pts A i)) = _
  rw [splitSegment_map,(A i).segment_refl]
  rfl

theorem splitSegment_trans {u v w : Obj A} (p : Path.Homotopic.Quotient u v)
    (q : Path.Homotopic.Quotient v w) :
    splitSegment A (p.trans q) = splitSegment A p ≫ splitSegment A q := by
  rcases u with ⟨i,u⟩
  rcases v with ⟨j,v⟩
  rcases w with ⟨k,w⟩
  obtain rfl := path_tag A (x := u) (y := v) p
  obtain rfl := path_tag A (x := v) (y := w) q
  obtain ⟨p,rfl⟩ := path_lift A (x := u) (y := v) p
  obtain ⟨q,rfl⟩ := path_lift A (x := v) (y := w) q
  have e : (p.trans q).map (pts A i) = (p.map (pts A i)).trans (q.map (pts A i)) :=
    (FundamentalGroupoid.map (pts A i)).map_comp
      (FundamentalGroupoid.fromPath p) (FundamentalGroupoid.fromPath q)
  rw [← e,splitSegment_map,splitSegment_map,splitSegment_map,(A i).segment_trans]
  rfl

theorem split_square' {g h : Arrow (A i).Obj} (p : Path g h) :
    splitSegment A (Path.Homotopic.Quotient.mk (p.map (A i).source) |>.map (pts A i)) ≫
      (vertex A).map (pack A i h).hom =
    (vertex A).map (pack A i g).hom ≫
      splitSegment A (Path.Homotopic.Quotient.mk (p.map (A i).target) |>.map (pts A i)) := by
  rw [splitSegment_map,splitSegment_map]
  exact congrArg (SigmaHom.mk (C := fun j => (A j).Orb) (i := i)) ((A i).square p)

theorem split_square {g h : Arrow (atlas A).Obj} (p : Path g h) :
    splitSegment A ⟦p.map (atlas A).source⟧ ≫ (vertex A).map h.hom =
      (vertex A).map g.hom ≫ splitSegment A ⟦p.map (atlas A).target⟧ := by
  rcases g with ⟨_,_,g⟩
  rcases h with ⟨_,_,h⟩
  cases g with
  | @mk i u v g =>
    cases h with
    | @mk j w z h =>
      obtain rfl := path_tag A (x := u) (y := w) ⟦p.map (atlas A).source⟧
      obtain ⟨q,rfl⟩ := arrow_path A (i := i) (g := ⟨u,v,g⟩) (h := ⟨w,z,h⟩) p
      exact split_square' A q

def splitData : Atlas.Descent (atlas A) (Paths A) where
  obj := (vertex A).obj
  segment := splitSegment A
  jump := (vertex A).map
  segment_refl := splitSegment_refl A
  segment_trans := splitSegment_trans A
  jump_id := (vertex A).map_id
  jump_comp := (vertex A).map_comp
  square := split_square A

def split : (atlas A).Orb ⥤ Paths A := (splitData A).functor

theorem split_segment (p : Path.Homotopic.Quotient x y) :
    (split A).map ((atlas A).segment (p.map (pts A i))) =
      SigmaHom.mk (C := fun j => (A j).Orb) (i := i) ((A i).segment p) :=
  ((splitData A).map_segment _).trans (splitSegment_map A p)

theorem split_jump (f : x ⟶ y) :
    (split A).map ((atlas A).jump ((inclusion A i).base.map f)) =
      SigmaHom.mk (C := fun j => (A j).Orb) (i := i) ((A i).jump f) :=
  (splitData A).map_jump _

end LeanK6.Divisibility.Orbifold.Coproduct
end
