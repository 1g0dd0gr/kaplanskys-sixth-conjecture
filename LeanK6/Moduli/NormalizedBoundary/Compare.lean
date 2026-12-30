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

public import LeanK6.Moduli.NormalizedBoundary.Descent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 27000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U : Site}

open Pseudofunctor
variable {ι : Type*} {V : ι → Site} {f : ∀ i, V i ⟶ S}
theorem opComp {f : T ⟶ S} {g : U ⟶ T} {q : U ⟶ S} (e : g ≫ f = q) :
    f.op.toLoc ≫ g.op.toLoc = q.op.toLoc := by subst q; rfl

theorem projected (G : Base ⥤ᵖ Cat.{1,1}) (X : G.obj (.mk (op S)))
    {C : Type 1} [Category.{1} C] (H : G.obj (.mk (op T)) ⥤ C)
    (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) :
    H.map (((G.toDescentData f).obj X).hom q a b e h) =
      H.map ((G.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc (opComp e)).inv.toNatTrans.app X) ≫
      H.map ((G.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc (opComp h)).hom.toNatTrans.app X) :=
  H.map_comp _ _

theorem canonical_shape (G : Base ⥤ᵖ Cat.{1,1}) (X : G.obj (.mk (op S)))
    (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) :
    ((G.toDescentData f).obj X).hom q a b e h =
      (G.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc (opComp e)).inv.toNatTrans.app X ≫
      (G.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc (opComp h)).hom.toNatTrans.app X :=
  rfl


def drop (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    (diagram m r).obj (.mk (op S)) ⥤ (roots m r).diagram.obj (.mk (op S)) :=
  Object.forget m r S

theorem hom_project (X : Object m r S) (f : T ⟶ S) (g : U ⟶ T) (q : U ⟶ S)
    (h : g ≫ f = q) :
    (drop m r U).map (((diagram m r).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
      (opComp h)).hom.toNatTrans.app X) =
      ((roots m r).diagram.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
        (opComp h)).hom.toNatTrans.app X.obj := by
  subst q
  erw [(diagram m r).mapComp'_eq_mapComp f.op.toLoc g.op.toLoc,
    (roots m r).diagram.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  rfl

theorem inv_project (X : Object m r S) (f : T ⟶ S) (g : U ⟶ T) (q : U ⟶ S)
    (h : g ≫ f = q) :
    (drop m r U).map (((diagram m r).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
      (opComp h)).inv.toNatTrans.app X) =
      ((roots m r).diagram.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
        (opComp h)).inv.toNatTrans.app X.obj := by
  subst q
  erw [(diagram m r).mapComp'_eq_mapComp f.op.toLoc g.op.toLoc,
    (roots m r).diagram.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  rfl

theorem canonical_split (X : Object m r S) (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (drop m r T).map ((((diagram m r).toDescentData f).obj X).hom q a b e h) =
      (drop m r T).map (((diagram m r).mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (opComp e)).inv.toNatTrans.app X) ≫
      (drop m r T).map (((diagram m r).mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc
        (opComp h)).hom.toNatTrans.app X) :=
  projected (diagram m r) X (drop m r T) q a b e h

theorem canonical_root (X : Object m r S) (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (((roots m r).diagram.toDescentData f).obj X.obj).hom q a b e h =
      ((roots m r).diagram.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (opComp e)).inv.toNatTrans.app X.obj ≫
      ((roots m r).diagram.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc
        (opComp h)).hom.toNatTrans.app X.obj :=
  canonical_shape (roots m r).diagram X.obj q a b e h

theorem eq_of_factors {C : Type*} [Category C] {A B D : C} {x y : A ⟶ D}
    {p p' : A ⟶ B} {v v' : B ⟶ D} (a : x = p ≫ v) (b : y = p' ≫ v')
    (k : p = p') (l : v = v') : x = y := by rw [a,b,k,l]

theorem canonical_map (X : Object m r S) (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (drop m r T).map ((((diagram m r).toDescentData f).obj X).hom q a b e h) =
      (((roots m r).diagram.toDescentData f).obj X.obj).hom q a b e h :=
  eq_of_factors (canonical_split X q a b e h) (canonical_root X q a b e h)
    (inv_project X (f i) a q e) (hom_project X (f j) b q h)

theorem canonical_restrict (X : Object m r S) (q : T ⟶ S) {i j : ι}
    (a : T ⟶ V i) (b : T ⟶ V j) (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (Descent.transition (canonical f X) q a b e h).map =
      Atlas.Descent.trans (Atlas.canonical f X.obj) q a b e h :=
  canonical_map X q a b e h

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
