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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Atlas
public import LeanK6.Moduli.Stacks.StackMaps.Fiber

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

structure Diagonal (X : Space.{u,v}) where
  U : Affine
  R : Affine
  a : Family X U
  s : Regular R U
  t : Regular R U
  equiv : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {x y : U.Pt K},
    (a.obj x ⟶ a.obj y) ≃ {r : R.Pt K // s.app r = x ∧ t.app r = y}
  natural : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) {x y : U.Pt K} (f : a.obj x ⟶ a.obj y),
    push φ (equiv f).val = (equiv (inv (a.base φ x) ≫ (X.pull φ).map f ≫ a.base φ y)).val

namespace Diagonal

variable {X : Space.{u,v}} (D : Diagonal X)
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {x y w z : D.U.Pt K}

def encode (f : D.a.obj x ⟶ D.a.obj y) : D.R.Pt K := (D.equiv f).val

def decode (r : D.R.Pt K) (hs : D.s.app r = x) (ht : D.t.app r = y) :
    D.a.obj x ⟶ D.a.obj y :=
  D.equiv.symm ⟨r,hs,ht⟩

theorem start (f : D.a.obj x ⟶ D.a.obj y) : D.s.app (D.encode f) = x :=
  (D.equiv f).property.1

theorem stop (f : D.a.obj x ⟶ D.a.obj y) : D.t.app (D.encode f) = y :=
  (D.equiv f).property.2

theorem push_encode (φ : K →ₐ[ℂ] L) (f : D.a.obj x ⟶ D.a.obj y) :
    push φ (D.encode f) =
      D.encode (inv (D.a.base φ x) ≫ (X.pull φ).map f ≫ D.a.base φ y) :=
  D.natural φ f

theorem encode_decode (r : D.R.Pt K) (hs : D.s.app r = x) (ht : D.t.app r = y) :
    D.encode (D.decode r hs ht) = r :=
  congrArg Subtype.val (D.equiv.apply_symm_apply ⟨r,hs,ht⟩)

theorem decode_encode (f : D.a.obj x ⟶ D.a.obj y) :
    D.decode (D.encode f) (D.start f) (D.stop f) = f :=
  D.equiv.symm_apply_apply f

theorem encoded (r : D.R.Pt K) :
    ∃ (x y : D.U.Pt K) (f : D.a.obj x ⟶ D.a.obj y), D.encode f = r :=
  ⟨_,_,D.decode r rfl rfl,D.encode_decode _ _ _⟩

theorem composable (r q : D.R.Pt K) (h : D.t.app r = D.s.app q) :
    ∃ (x y z : D.U.Pt K) (f : D.a.obj x ⟶ D.a.obj y) (g : D.a.obj y ⟶ D.a.obj z),
      D.encode f = r ∧ D.encode g = q :=
  ⟨_,_,_,D.decode r rfl rfl,D.decode q h.symm rfl,D.encode_decode _ _ _,D.encode_decode _ _ _⟩

theorem triple (r q p : D.R.Pt K) (h : D.t.app r = D.s.app q) (k : D.t.app q = D.s.app p) :
    ∃ (x y z w : D.U.Pt K) (f : D.a.obj x ⟶ D.a.obj y) (g : D.a.obj y ⟶ D.a.obj z)
      (l : D.a.obj z ⟶ D.a.obj w), D.encode f = r ∧ D.encode g = q ∧ D.encode l = p :=
  ⟨_,_,_,_,D.decode r rfl rfl,D.decode q h.symm rfl,D.decode p k.symm rfl,
    D.encode_decode _ _ _,D.encode_decode _ _ _,D.encode_decode _ _ _⟩

def units : NaturalMap D.U D.R where
  app u := D.encode (𝟙 (D.a.obj u))
  push_app φ u := by
    rw [D.push_encode,(X.pull φ).map_id,Category.id_comp,IsIso.inv_hom_id]

def opposite (r : D.R.Pt K) : D.R.Pt K := D.encode (inv (D.decode r rfl rfl))

theorem opposite_eq (r : D.R.Pt K) (hs : D.s.app r = x) (ht : D.t.app r = y) :
    D.opposite r = D.encode (inv (D.decode r hs ht)) := by
  subst x y
  rfl

theorem opposite_encode (f : D.a.obj x ⟶ D.a.obj y) :
    D.opposite (D.encode f) = D.encode (inv f) := by
  rw [D.opposite_eq _ (D.start f) (D.stop f)]
  simp only [D.decode_encode]

def inverses : NaturalMap D.R D.R where
  app := D.opposite
  push_app φ r := by
    obtain ⟨x,y,f,rfl⟩ := D.encoded r
    rw [D.opposite_encode,D.push_encode,D.push_encode,D.opposite_encode]
    simp only [CategoryTheory.Functor.map_inv,IsIso.inv_comp,IsIso.inv_inv,Category.assoc]

end Diagonal

end LeanK6.Divisibility.Algebraic.Fibered
end
