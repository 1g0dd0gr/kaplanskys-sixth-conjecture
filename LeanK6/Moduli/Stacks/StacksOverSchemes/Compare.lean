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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.CompareArrow
public import LeanK6.Moduli.Stacks.StackMaps.Compare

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
open scoped CategoryTheory.Prod

variable {A D B : Presentation} {X Y Z : Space.{u,v}} {F G : PairMap X Y Z}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

theorem Chart.encode_square (c : Chart B Z) {x y z w : B.U.Pt K}
    {i : c.atlas.obj x ⟶ c.atlas.obj y} {j : c.atlas.obj y ⟶ c.atlas.obj w}
    {k : c.atlas.obj x ⟶ c.atlas.obj z} {l : c.atlas.obj z ⟶ c.atlas.obj w}
    (h : i ≫ j = k ≫ l) {r s t u : B.R.Pt K}
    (hr : r = c.encode i) (hs : s = c.encode j) (ht : t = c.encode k) (hu : u = c.encode l)
    {p : B.t.app r = B.s.app s} {q : B.t.app t = B.s.app u} :
    B.mul r s p = B.mul t u q := by
  subst r s t u
  exact (c.encode_comp i j).symm.trans ((congrArg c.encode h).trans (c.encode_comp k l))

namespace Modification

variable (η : Modification F G) (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas (G.pair a.atlas b.atlas) (A.dim + D.dim))

def present : TwoMorphism (F.present a b c R) (G.present a b c S) where
  r := (η.naturalMap a b c R S).regular
  source _ _ _ x y h := (congrArg B.s.app (η.regular_app a b c R S x y h)).trans (c.s _)
  target _ _ _ x y h := (congrArg B.t.app (η.regular_app a b c R S x y h)).trans (c.t _)
  natural _ _ _ x y x' y' r t h k l m :=
    c.encode_square (η.comparison_square a b c R S x y x' y' r t h k l m)
      (F.present_arrow a b c R ⟨x,y,r,t,h,k⟩)
      (η.regular_app a b c R S y y' (k.symm.trans m))
      (η.regular_app a b c R S x x' (h.symm.trans l))
      (G.present_arrow a b c S ⟨x',y',r,t,l,m⟩)

theorem present_app (x : R.W.Pt K) (y : S.W.Pt K) (h : R.p.app x = S.p.app y) :
    (η.present a b c R S).app x y h =
      c.encode (R.iso.app x ≫ η.component a.atlas b.atlas _ _ h ≫ inv (S.iso.app y)) :=
  η.regular_app a b c R S x y h

end Modification

namespace PairMap

variable (F : PairMap X Y Z) (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R S : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))

def compare : TwoMorphism (F.present a b c R) (F.present a b c S) :=
  (Modification.identity F).present a b c R S

theorem compare_app (x : R.W.Pt K) (y : S.W.Pt K) (h : R.p.app x = S.p.app y) :
    (F.compare a b c R S).app x y h =
      c.encode (R.iso.app x ≫ eqToHom (congrArg (F.pair a.atlas b.atlas).obj h) ≫
        inv (S.iso.app y)) := by
  rw [compare,Modification.present_app]
  simp only [Modification.component,Modification.identity,NatTrans.id_app]
  erw [Category.id_comp]

theorem compare_decode (x : R.W.Pt K) (y : S.W.Pt K) (h : R.p.app x = S.p.app y) :
    c.decode ((F.compare a b c R S).app x y h)
      ((F.compare a b c R S).source K x y h) ((F.compare a b c R S).target K x y h) =
      R.iso.app x ≫ eqToHom (congrArg (F.pair a.atlas b.atlas).obj h) ≫ inv (S.iso.app y) := by
  apply c.encode_injective
  rw [c.encode_decode,F.compare_app]

theorem compare_self (x : R.W.Pt K) :
    (F.compare a b c R R).app x x rfl = B.e.app (R.z.app x) := by
  rw [F.compare_app,eqToHom_refl,Category.id_comp,IsIso.hom_inv_id,c.encode_id]

theorem compare_comp (T : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    (x : R.W.Pt K) (y : S.W.Pt K) (z : T.W.Pt K)
    (h : R.p.app x = S.p.app y) (k : S.p.app y = T.p.app z) :
    B.mul ((F.compare a b c R S).app x y h) ((F.compare a b c S T).app y z k)
      (((F.compare a b c R S).target K x y h).trans ((F.compare a b c S T).source K y z k).symm) =
      (F.compare a b c R T).app x z (h.trans k) := by
  let p := F.compare a b c R S
  let q := F.compare a b c S T
  have e := congrArg c.encode (c.decode_comp (p.app x y h) (q.app y z k)
    (p.source K x y h) (p.target K x y h) (q.source K y z k) (q.target K y z k))
  rw [c.encode_decode] at e
  refine e.trans ?_
  unfold p q
  rw [F.compare_decode,F.compare_decode,F.compare_app]
  simp only [Category.assoc,IsIso.inv_hom_id_assoc,eqToHom_trans_assoc]

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end
