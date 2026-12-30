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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.CompareBase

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

namespace Modification

variable (η : Modification F G) (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas (G.pair a.atlas b.atlas) (A.dim + D.dim))

def comparison (x : R.W.Pt K) (y : S.W.Pt K) (h : R.p.app x = S.p.app y) :
    c.atlas.obj (R.z.app x) ⟶ c.atlas.obj (S.z.app y) :=
  R.iso.app x ≫ η.component a.atlas b.atlas _ _ h ≫ inv (S.iso.app y)

theorem comparison_push (φ : K →ₐ[ℂ] L) (x : R.W.Pt K) (y : S.W.Pt K)
    (h : R.p.app x = S.p.app y) :
    inv (c.atlas.along φ _ _ (R.z.push_app φ x)) ≫
      (Z.pull φ).map (η.comparison a b c R S x y h) ≫
        c.atlas.along φ _ _ (S.z.push_app φ y) =
    η.comparison a b c R S (Affine.push φ x) (Affine.push φ y)
      (by rw [← R.p.push_app,← S.p.push_app,h]) := by
  rw [comparison,Functor.map_comp,Functor.map_comp,Category.assoc,← Category.assoc,R.iso.left]
  rw [comparison,← η.component_push a.atlas b.atlas φ _ _ _ _ h
    (R.p.push_app φ x) (S.p.push_app φ y)]
  simp only [Category.assoc,S.iso.right]

theorem comparison_square (x y : R.W.Pt K) (x' y' : S.W.Pt K)
    (r : A.R.Pt K) (t : D.R.Pt K)
    (h : Affine.pair (A.s.app r) (D.s.app t) = R.p.app x)
    (k : Affine.pair (A.t.app r) (D.t.app t) = R.p.app y)
    (l : Affine.pair (A.s.app r) (D.s.app t) = S.p.app x')
    (m : Affine.pair (A.t.app r) (D.t.app t) = S.p.app y') :
    R.iso.conjugate (u:=x) (v:=y) (F.image a b c R ⟨x,y,r,t,h,k⟩) ≫
      η.comparison a b c R S y y' (k.symm.trans m) =
    η.comparison a b c R S x x' (h.symm.trans l) ≫
      S.iso.conjugate (u:=x') (v:=y') (G.image a b c S ⟨x',y',r,t,l,m⟩) := by
  have e : F.image a b c R ⟨x,y,r,t,h,k⟩ ≫
      η.component a.atlas b.atlas _ _ (k.symm.trans m) =
    η.component a.atlas b.atlas _ _ (h.symm.trans l) ≫ G.image a b c S ⟨x',y',r,t,l,m⟩ :=
    η.component_natural a b _ _ _ _ r t h k l m
  simp only [Lift.conjugate,comparison,Category.assoc,IsIso.inv_hom_id_assoc]
  rw [← Category.assoc (F.image _ _ _ _ _),e,Category.assoc]

def naturalMap : NaturalMap (Affine.fiber R.p S.p) B.R where
  app w := c.encode (η.comparison a b c R S (Affine.left (Affine.forget w))
    (Affine.right (Affine.forget w)) (Affine.compatible w))
  push_app φ w := by
    rw [c.push_encode φ _ (R.z.push_app φ (Affine.left (Affine.forget w)))
      (S.z.push_app φ (Affine.right (Affine.forget w))),η.comparison_push]
    rfl

theorem regular_app (x : R.W.Pt K) (y : S.W.Pt K) (h : R.p.app x = S.p.app y) :
    (η.naturalMap a b c R S).regular.app (Affine.glue x y h) =
      c.encode (η.comparison a b c R S x y h) :=
  (η.naturalMap a b c R S).regular_app _

end Modification
end LeanK6.Divisibility.Algebraic.Fibered
end
