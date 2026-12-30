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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.GeometryChoiceFunctor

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

namespace Choice

variable {P Q : Presentation}
variable (a : Chart P X) (b : Chart Q X)
  (R : Cover b.atlas a.atlas P.dim) (S : Cover a.atlas b.atlas Q.dim)

def pointAt {M : Presentation} (c : Chart M X) (x : M.atlas.Orb) : X.fiber ℂ :=
  c.atlas.obj (M.point (M.atlas.point x))

def forwardPoint (x : P.atlas.Orb) :
    pointAt b ((equivalence a b R S).functor.obj x) ⟶ pointAt a x :=
  let L := RefineAtlas.localRefinement P R.p R.smooth R.etale R.surj
  let u := P.atlas.point x
  let w := RefineAtlas.point P R.p (L.lift u ⟨u,L.mem u⟩)
  let h : R.p.map w = P.point u := congrArg P.point (L.above (L.mem u))
  R.iso.app w ≫ eqToHom (congrArg a.atlas.obj h)

def backwardPoint (x : Q.atlas.Orb) :
    pointAt a ((equivalence a b R S).inverse.obj x) ⟶ pointAt b x :=
  let L := weakRefinement a b R S
  let u := Q.atlas.point x
  let w := RefineAtlas.point P R.p (L.lift u ⟨u,L.mem u⟩)
  let g := L.link (L.mem u)
  inv (R.iso.app w) ≫ b.decode (Q.raw g) (Q.raw_s g) (Q.raw_t g)

end Choice

namespace Geometry

variable (G H : Geometry X)

theorem change_index (x : G.dm.Orb) :
    H.component ((G.change H).obj x) = G.tag H (G.component x) := rfl

def change_point (x : G.dm.Orb) :
    H.objectAt ((G.change H).obj x) ⟶ G.objectAt x :=
  let i := G.component x
  Choice.forwardPoint (G.chart i).chart (H.chart (G.tag H i)).chart
    (G.coverTo H i) (G.coverFrom H i) ((split G.dm.charts).obj x).2

structure ReturnObject (y : H.dm.Orb) where
  obj : G.dm.Orb
  compare : (G.change H).obj obj ≅ y
  point : G.objectAt obj ⟶ H.objectAt y

def returnOnPart (j : H.I) (y : (H.dm.charts j).Orb) (i : G.I) (h : G.tag H i = j) :
    G.ReturnObject H ((embed H.dm.charts j).obj y) := by
  subst j
  let E := G.partEquivalence H i
  exact ⟨(embed G.dm.charts i).obj (E.inverse.obj y),
    (embed H.dm.charts (G.tag H i)).mapIso (E.counitIso.app y),
    Choice.backwardPoint (G.chart i).chart (H.chart (G.tag H i)).chart
      (G.coverTo H i) (G.coverFrom H i) y⟩

def returnObject (y : H.dm.Orb) : G.ReturnObject H y :=
  G.returnOnPart H (H.component y) ((split H.dm.charts).obj y).2
    (H.tag G (H.component y)) (H.tag_back G (H.component y))

theorem return_index (y : H.dm.Orb) :
    G.component (G.returnObject H y).obj = H.tag G (H.component y) :=
  ((H.tag_eq G).mpr ⟨_,_,⟨inv (G.returnObject H y).point⟩⟩).symm

end Geometry
end LeanK6.Divisibility.Algebraic.Fibered
end
