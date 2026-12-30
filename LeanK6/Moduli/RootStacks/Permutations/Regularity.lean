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

public import LeanK6.Moduli.RootStacks.Permutations.Component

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


open Set Topology
namespace Switch
variable {A D B : Presentation} {X Y Z : Space.{u,v}}
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
variable (F : PairMap X Y Z)


variable (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas (F.swap.pair b.atlas a.atlas) (D.dim + A.dim))


def comparison (x : R.W.Pt K) (y : S.W.Pt K) (h : rev (R.p.app x) = S.p.app y) :
    c.atlas.obj (R.z.app x) ⟶ c.atlas.obj (S.z.app y) :=
  R.iso.app x ≫ component F a.atlas b.atlas _ _ h ≫ inv (S.iso.app y)

theorem comparison_push (φ : K →ₐ[ℂ] L) (x : R.W.Pt K) (y : S.W.Pt K)
    (h : rev (R.p.app x) = S.p.app y) :
    inv (c.atlas.along φ _ _ (R.z.push_app φ x)) ≫
      (Z.pull φ).map (comparison F a b c R S x y h) ≫
        c.atlas.along φ _ _ (S.z.push_app φ y) =
    comparison F a b c R S (Affine.push φ x) (Affine.push φ y)
      (by rw [← R.p.push_app,← S.p.push_app,← rev_push,h]) := by
  rw [comparison,Functor.map_comp,Functor.map_comp,Category.assoc,← Category.assoc,R.iso.left]
  rw [comparison,← component_push F a.atlas b.atlas φ _ _ _ _ h
    (R.p.push_app φ x) (S.p.push_app φ y)]
  simp only [Category.assoc,S.iso.right]

theorem compare_arrows (x y : R.W.Pt K) (x' y' : S.W.Pt K)
    (r : A.R.Pt K) (t : D.R.Pt K)
    (h : Affine.pair (A.s.app r) (D.s.app t) = R.p.app x)
    (k : Affine.pair (A.t.app r) (D.t.app t) = R.p.app y)
    (l : Affine.pair (D.s.app t) (A.s.app r) = S.p.app x')
    (m : Affine.pair (D.t.app t) (A.t.app r) = S.p.app y') :
    R.iso.conjugate (u:=x) (v:=y) (F.image a b c R ⟨x,y,r,t,h,k⟩) ≫
      comparison F a b c R S y y' (relates k m) =
    comparison F a b c R S x x' (relates h l) ≫
      S.iso.conjugate (u:=x') (v:=y') (F.swap.image b a c S ⟨x',y',t,r,l,m⟩) := by
  have e : F.image a b c R ⟨x,y,r,t,h,k⟩ ≫
      component F a.atlas b.atlas _ _ (relates k m) =
    component F a.atlas b.atlas _ _ (relates h l) ≫ F.swap.image b a c S ⟨x',y',t,r,l,m⟩ :=
    component_natural F a b _ _ _ _ r t h k l m
  simp only [Lift.conjugate,comparison,Category.assoc,IsIso.inv_hom_id_assoc]
  rw [← Category.assoc (F.image _ _ _ _ _),e,Category.assoc]

def change : NaturalMap (Affine.fiber (exchange R.p).regular S.p) B.R where
  app w := c.encode (comparison F a b c R S (Affine.left (Affine.forget w))
    (Affine.right (Affine.forget w))
    (((exchange R.p).regular_app _).symm.trans (Affine.compatible w)))
  push_app φ w := by
    rw [c.push_encode φ _ (R.z.push_app φ (Affine.left (Affine.forget w)))
      (S.z.push_app φ (Affine.right (Affine.forget w))),comparison_push]
    rfl

theorem regular_app (x : R.W.Pt K) (y : S.W.Pt K) (h : rev (R.p.app x) = S.p.app y) :
    (change F a b c R S).regular.app
      (Affine.glue (f:=(exchange R.p).regular) (g:=S.p) x y
        (((exchange R.p).regular_app _).trans h)) =
      c.encode (comparison F a b c R S x y h) :=
  (change F a b c R S).regular_app _

end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
