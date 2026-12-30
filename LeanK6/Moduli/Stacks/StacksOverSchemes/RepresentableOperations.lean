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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.RepresentableArrows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

universe u v

namespace Diagonal

variable {X : Space.{u,v}} (D : Diagonal X)
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {x y w z : D.U.Pt K}

def composite (r q : D.R.Pt K) (h : D.t.app r = D.s.app q) : D.R.Pt K :=
  D.encode (D.decode r rfl rfl ≫ D.decode q h.symm rfl)

theorem composite_eq (r q : D.R.Pt K) (h : D.t.app r = D.s.app q)
    (hs : D.s.app r = x) (ht : D.t.app r = y) (ks : D.s.app q = y) (kt : D.t.app q = z) :
    D.composite r q h = D.encode (D.decode r hs ht ≫ D.decode q ks kt) := by
  subst hs ht kt
  rfl

theorem composite_encode (f : D.a.obj x ⟶ D.a.obj y) (g : D.a.obj y ⟶ D.a.obj z)
    (h : D.t.app (D.encode f) = D.s.app (D.encode g)) :
    D.composite (D.encode f) (D.encode g) h = D.encode (f ≫ g) := by
  rw [D.composite_eq _ _ h (D.start f) (D.stop f) (D.start g) (D.stop g)]
  rw [D.decode_encode,D.decode_encode]

theorem composite_of (f : D.a.obj x ⟶ D.a.obj y) (g : D.a.obj y ⟶ D.a.obj z)
    {r q : D.R.Pt K} (hr : D.encode f = r) (hq : D.encode g = q)
    (h : D.t.app r = D.s.app q) : D.composite r q h = D.encode (f ≫ g) := by
  subst r q
  exact D.composite_encode f g h

theorem push_composite (φ : K →ₐ[ℂ] L) (r q : D.R.Pt K)
    (h : D.t.app r = D.s.app q) (k : D.t.app (push φ r) = D.s.app (push φ q)) :
    push φ (D.composite r q h) = D.composite (push φ r) (push φ q) k := by
  obtain ⟨x,y,z,f,g,rfl,rfl⟩ := D.composable r q h
  rw [D.composite_encode,D.push_encode]
  refine Eq.trans ?_ (D.composite_of _ _ (D.push_encode φ f).symm (D.push_encode φ g).symm k).symm
  simp only [CategoryTheory.Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc]

def composition : NaturalMap (fiber D.t D.s) D.R where
  app u := D.composite (left (forget u)) (right (forget u)) (compatible u)
  push_app φ u := D.push_composite φ _ _ (compatible u) (compatible (push φ u))

theorem composition_glue (r q : D.R.Pt K) (h : D.t.app r = D.s.app q) :
    D.composition.app (glue r q h) = D.composite r q h := rfl

def operations : Operations where
  U := D.U
  R := D.R
  s := D.s
  t := D.t
  e := D.units.regular
  i := D.inverses.regular
  product := D.composition.polynomial
  lands _ _ _ r q h := D.composition.regular.lands _ (glue r q h)

theorem e_app (x : D.U.Pt K) :
    D.operations.e.app x = D.encode (𝟙 (D.a.obj x)) := D.units.regular_app x

theorem i_app (r : D.R.Pt K) :
    D.operations.i.app r = D.opposite r := D.inverses.regular_app r

theorem i_encode (f : D.a.obj x ⟶ D.a.obj y) :
    D.operations.i.app (D.encode f) = D.encode (inv f) :=
  (D.i_app _).trans (D.opposite_encode f)

theorem mul_app (r q : D.R.Pt K) (h : D.t.app r = D.s.app q) :
    D.operations.mul r q h = D.composite r q h :=
  D.composition.regular_app (glue r q h)

theorem mul_encode (f : D.a.obj x ⟶ D.a.obj y) (g : D.a.obj y ⟶ D.a.obj z)
    (h : D.t.app (D.encode f) = D.s.app (D.encode g)) :
    D.operations.mul (D.encode f) (D.encode g) h = D.encode (f ≫ g) :=
  (D.mul_app _ _ _).trans (D.composite_encode f g h)

theorem mul_of (f : D.a.obj x ⟶ D.a.obj y) (g : D.a.obj y ⟶ D.a.obj z)
    {r q : D.R.Pt K} (hr : D.encode f = r) (hq : D.encode g = q)
    (h : D.t.app r = D.s.app q) : D.operations.mul r q h = D.encode (f ≫ g) :=
  (D.mul_app _ _ _).trans (D.composite_of f g hr hq h)

end Diagonal

end LeanK6.Divisibility.Algebraic.Fibered
end
