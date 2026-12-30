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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Space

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

abbrev ArrowFiber (P : Presentation) {K : Type} [CommRing K] [Algebra ℂ K]
    (x y : P.U.Pt K) := {r : P.R.Pt K // P.s.app r = x ∧ P.t.app r = y}

structure Chart (P : Presentation) (X : Space.{u,v}) where
  atlas : Family X P.U
  equiv : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {x y : P.U.Pt K},
    (atlas.obj x ⟶ atlas.obj y) ≃ ArrowFiber P x y
  identity : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (x : P.U.Pt K),
    (equiv (𝟙 (atlas.obj x))).val = P.e.app x
  composition : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {x y z : P.U.Pt K}
    (f : atlas.obj x ⟶ atlas.obj y) (g : atlas.obj y ⟶ atlas.obj z),
    (equiv (f ≫ g)).val = P.mul (equiv f).val (equiv g).val
      ((equiv f).property.2.trans (equiv g).property.1.symm)
  natural : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) {x y : P.U.Pt K} (f : atlas.obj x ⟶ atlas.obj y),
    Affine.push φ (equiv f).val =
      (equiv (inv (atlas.base φ x) ≫ (X.pull φ).map f ≫ atlas.base φ y)).val

namespace Chart

variable {P : Presentation} {X : Space.{u,v}} (c : Chart P X)
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  {x y z : P.U.Pt K}

def encode (f : c.atlas.obj x ⟶ c.atlas.obj y) : P.R.Pt K := (c.equiv f).val

def decode (r : P.R.Pt K) {x y : P.U.Pt K} (hs : P.s.app r = x) (ht : P.t.app r = y) :
    c.atlas.obj x ⟶ c.atlas.obj y := c.equiv.symm ⟨r,hs,ht⟩

theorem s (f : c.atlas.obj x ⟶ c.atlas.obj y) : P.s.app (c.encode f) = x :=
  (c.equiv f).property.1

theorem t (f : c.atlas.obj x ⟶ c.atlas.obj y) : P.t.app (c.encode f) = y :=
  (c.equiv f).property.2

@[simp] theorem encode_decode (r : P.R.Pt K) (hs : P.s.app r = x) (ht : P.t.app r = y) :
    c.encode (c.decode r hs ht) = r :=
  congrArg Subtype.val (c.equiv.apply_symm_apply ⟨r,hs,ht⟩)

@[simp] theorem decode_encode (f : c.atlas.obj x ⟶ c.atlas.obj y) :
    c.decode (c.encode f) (c.s f) (c.t f) = f := c.equiv.symm_apply_apply f

theorem encode_injective :
    Function.Injective (c.encode (x:=x) (y:=y)) :=
  fun _ _ h => c.equiv.injective (Subtype.ext h)

@[simp] theorem encode_id (x : P.U.Pt K) : c.encode (𝟙 (c.atlas.obj x)) = P.e.app x :=
  c.identity x

theorem encode_comp (f : c.atlas.obj x ⟶ c.atlas.obj y) (g : c.atlas.obj y ⟶ c.atlas.obj z) :
    c.encode (f ≫ g) = P.mul (c.encode f) (c.encode g) ((c.t f).trans (c.s g).symm) :=
  c.composition f g

@[simp] theorem decode_id (x : P.U.Pt K) :
    c.decode (P.e.app x) ((P.laws K).se x) ((P.laws K).te x) = 𝟙 (c.atlas.obj x) := by
  apply c.encode_injective
  rw [c.encode_decode,c.encode_id]

theorem decode_comp (r q : P.R.Pt K) (hs : P.s.app r = x) (ht : P.t.app r = y)
    (ks : P.s.app q = y) (kt : P.t.app q = z) :
    c.decode (P.mul r q (ht.trans ks.symm))
      (((P.laws K).sm r q _).trans hs) (((P.laws K).tm r q _).trans kt) =
      c.decode r hs ht ≫ c.decode q ks kt := by
  apply c.encode_injective
  rw [c.encode_decode,c.encode_comp]
  congr 1 <;> exact (c.encode_decode _ _ _).symm

theorem decode_inv (r : P.R.Pt K) (hs : P.s.app r = x) (ht : P.t.app r = y) :
    c.decode (P.i.app r) (((P.laws K).si r).trans ht) (((P.laws K).ti r).trans hs) =
      inv (c.decode r hs ht) := by
  subst x y
  apply (cancel_epi (c.decode r rfl rfl)).mp
  rw [← c.decode_comp,IsIso.hom_inv_id]
  apply c.encode_injective
  rw [c.encode_decode,c.encode_id]
  exact (P.laws K).right_inv r

theorem encode_inv (f : c.atlas.obj x ⟶ c.atlas.obj y) :
    c.encode (inv f) = P.i.app (c.encode f) := by
  have e := c.decode_inv (c.encode f) (c.s f) (c.t f)
  rw [c.decode_encode] at e
  rw [← e,c.encode_decode]

theorem push_encode (φ : K →ₐ[ℂ] L) (f : c.atlas.obj x ⟶ c.atlas.obj y)
    {x' y' : P.U.Pt L} (hx : Affine.push φ x = x') (hy : Affine.push φ y = y') :
    Affine.push φ (c.encode f) =
      c.encode (inv (c.atlas.along φ x x' hx) ≫ (X.pull φ).map f ≫ c.atlas.along φ y y' hy) := by
  subst x' y'
  rw [c.atlas.along_refl,c.atlas.along_refl]
  exact c.natural φ f

theorem push_decode (φ : K →ₐ[ℂ] L) (r : P.R.Pt K)
    (hs : P.s.app r = x) (ht : P.t.app r = y)
    {x' y' : P.U.Pt L} (hx : Affine.push φ x = x') (hy : Affine.push φ y = y') :
    c.decode (Affine.push φ r) (by rw [← P.s.push_app,hs,hx]) (by rw [← P.t.push_app,ht,hy]) =
      inv (c.atlas.along φ x x' hx) ≫ (X.pull φ).map (c.decode r hs ht) ≫
        c.atlas.along φ y y' hy := by
  apply c.encode_injective
  rw [c.encode_decode,← c.push_encode,c.encode_decode]

theorem along_decode (φ : K →ₐ[ℂ] L) (r : P.R.Pt K)
    (hs : P.s.app r = x) (ht : P.t.app r = y)
    {x' y' : P.U.Pt L} (hx : Affine.push φ x = x') (hy : Affine.push φ y = y') :
    (X.pull φ).map (c.decode r hs ht) ≫ c.atlas.along φ y y' hy =
      c.atlas.along φ x x' hx ≫ c.decode (Affine.push φ r)
        (by rw [← P.s.push_app,hs,hx]) (by rw [← P.t.push_app,ht,hy]) := by
  rw [c.push_decode φ r hs ht hx hy,IsIso.hom_inv_id_assoc]

end Chart

end LeanK6.Divisibility.Algebraic.Fibered
end
