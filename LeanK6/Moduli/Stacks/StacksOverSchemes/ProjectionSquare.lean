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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProjectionLift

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

open Orbifold ChartMaps
open Set Topology Filter

namespace Projection

variable {J : GrothendieckTopology Site} {X Y : StackOnSite.{u,v} J}
    {A D B : Presentation} {K L : Type}
    [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

variable (a : Chart A X.space) (b : Chart D Y.space) (c : Chart B X.space)
    (R : Cover c.atlas ((first X Y).pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas a.atlas A.dim)

theorem move_decode (e : A.R.Pt K) {x y z t : A.U.Pt K} (hx : A.s.app e = x)
    (hy : A.t.app e = y) (h : x = z) (k : y = t) :
    a.decode e hx hy ≫ eqToHom (congrArg a.atlas.obj k) =
    eqToHom (congrArg a.atlas.obj h) ≫ a.decode e (hx.trans h) (hy.trans k) := by
  subst z t
  simp

theorem conjugate_square (w : RefinedArrow A D R.p K) (x y : S.W.Pt K)
    (h : (forgetSecond a b c R).app w.u = S.p.app x)
    (k : (forgetSecond a b c R).app w.v = S.p.app y)
    (hx : A.s.app w.a = S.p.app x) (hy : A.t.app w.a = S.p.app y) :
    R.iso.conjugate (u:=w.u) (v:=w.v) ((first X Y).image a b c R w) ≫
        junction a b c R S w.v y k =
    junction a b c R S w.u x h ≫
        S.iso.conjugate (u:=x) (v:=y) (a.decode w.a hx hy) := by
  have t := move_decode a w.a (congrArg Affine.left w.source) (congrArg Affine.left w.target) h k
  change (R.iso.app w.u ≫ a.decode w.a (congrArg Affine.left w.source)
      (congrArg Affine.left w.target) ≫ inv (R.iso.app w.v)) ≫
        R.iso.app w.v ≫ eqToHom (congrArg a.atlas.obj k) ≫ inv (S.iso.app y) =
    (R.iso.app w.u ≫ eqToHom (congrArg a.atlas.obj h) ≫ inv (S.iso.app x)) ≫
        S.iso.app x ≫ a.decode w.a hx hy ≫ inv (S.iso.app y)
  simp only [Category.assoc,IsIso.inv_hom_id_assoc]
  erw [← Category.assoc (a.decode _ _ _),t,Category.assoc]

abbrev morph := (first X Y).present a b c R

open RefineAtlas

def left (d : D.Obj) : (atlas A S.p).Map (ChartMaps.product A.atlas D.atlas) :=
  via (proj A S.p) ((ChartMaps.coordinate A.atlas D.atlas).left d)

variable (d : D.Obj) {i j : A.Obj × D.Obj} {x y : (atlas A S.p).Obj}
local notation "P" => morph a b c R
local notation "M" => left a c S d

theorem over (h : (M).base.obj x ∈ (P).U i) :
    (forgetSecond a b c R).map ((P).sectionAt i ⟨(M).base.obj x,h⟩) =
      S.p.map (RefineAtlas.point A S.p x) :=
  congrArg Affine.left ((P).section_eq h)

def liftChange (h : (M).base.obj x ∈ (P).U i) :
    (P).obj i ⟨(M).base.obj x,h⟩ ⟶ (Choice.compare a c S.iso).base.obj x :=
  B.arrow (c.encode (junction a b c R S _ _ (over a b c R S d h))) (c.s _) (c.t _)

theorem liftChange_square (h : (M).base.obj x ∈ (P).U i)
    (k : (M).base.obj y ∈ (P).U j) (g : x ⟶ y) :
    (P).arrow h k ((M).base.map g) ≫ liftChange a b c R S d k =
      liftChange a b c R S d h ≫ (Choice.compare a c S.iso).base.map g := by
  let w : RefinedArrow A D R.p ℂ :=
    ⟨_,_,raw A S.p g,D.raw (𝟙 d),(P).start h ((M).base.map g),(P).stop k ((M).base.map g)⟩
  apply Subtype.ext
  refine c.encode_square (p:=?_) (q:=?_)
    (conjugate_square a b c R S w _ _ (over a b c R S d h) (over a b c R S d k)
      (raw_s A S.p g) (raw_t A S.p g))
    ((first X Y).present_arrow a b c R w) rfl rfl rfl
  · rw [(first X Y).present_arrow a b c R w]
    exact (c.t _).trans (c.s _).symm
  · exact (c.t _).trans (c.s _).symm

end Projection

end LeanK6.Divisibility.Algebraic.Fibered
end
