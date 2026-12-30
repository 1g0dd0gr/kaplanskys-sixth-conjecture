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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ChoiceArrow
public import LeanK6.Moduli.Stacks.StacksOverSchemes.RefineAtlas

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
open Topology Set Filter

variable {P Q : Presentation} {X : Space.{u,v}}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace Choice

variable (a : Chart P X) (b : Chart Q X) {W : Affine}
    {p : Regular W P.U} {z : Regular W Q.U} (R : Lift b.atlas a.atlas p z)

theorem transfer_id (x : W.Pt K) :
    transfer a b R x x (P.e.app (p.app x)) ((P.laws K).se _) ((P.laws K).te _) =
      Q.e.app (z.app x) := by
  rw [transfer,a.decode_id,R.unit,b.encode_id]

theorem transfer_comp (x y w : W.Pt K) (r q : P.R.Pt K)
    (hs : P.s.app r = p.app x) (ht : P.t.app r = p.app y)
    (ks : P.s.app q = p.app y) (kt : P.t.app q = p.app w) :
    transfer a b R x w (P.mul r q (ht.trans ks.symm))
      (((P.laws K).sm r q _).trans hs) (((P.laws K).tm r q _).trans kt) =
    Q.mul (transfer a b R x y r hs ht) (transfer a b R y w q ks kt)
      ((stop a b R x y r hs ht).trans (start a b R y w q ks kt).symm) := by
  rw [transfer,a.decode_comp r q hs ht ks kt,R.comp,b.encode_comp]
  rfl

open RefineAtlas

def object (Q : Presentation) {P : Presentation} {W : Affine} (p : Regular W P.U)
    (z : Regular W Q.U) (x : (atlas P p).Obj) : Q.atlas.Obj := Q.point.symm (z.map (point P p x))

def forward {x y : (atlas P p).Obj} (f : x ⟶ y) :
    object Q p z x ⟶ object Q p z y :=
  Q.arrow (transfer a b R _ _ (raw P p f) (raw_s P p f) (raw_t P p f))
    (start a b R _ _ _ _ _) (stop a b R _ _ _ _ _)

def backward {x y : (atlas P p).Obj} (f : object Q p z x ⟶ object Q p z y) :
    x ⟶ y :=
  arrow P p (transfer b a R.reverse _ _ (Q.raw f) (Q.raw_s f) (Q.raw_t f))
    (start b a R.reverse _ _ _ _ _) (stop b a R.reverse _ _ _ _ _)

theorem forward_backward {x y : (atlas P p).Obj} (f : object Q p z x ⟶ object Q p z y) :
    forward a b R (backward a b R f) = f := by
  apply Subtype.ext
  exact transfer_reverse a b R (point P p x) (point P p y) (Q.raw f) (Q.raw_s f) (Q.raw_t f)

theorem backward_forward {x y : (atlas P p).Obj} (f : x ⟶ y) :
    backward a b R (forward a b R f) = f := by
  apply Subtype.ext
  exact reverse_transfer a b R (point P p x) (point P p y) (raw P p f) (raw_s P p f) (raw_t P p f)

def functor : (atlas P p).Obj ⥤ Q.atlas.Obj where
  obj := object Q p z
  map := forward a b R
  map_id x := Subtype.ext (transfer_id a b R (point P p x))
  map_comp f g := Subtype.ext (transfer_comp a b R _ _ _ (raw P p f) (raw P p g)
    (raw_s P p f) (raw_t P p f) (raw_s P p g) (raw_t P p g))

def compare : (atlas P p).Map Q.atlas where
  base := functor a b R
  objects := Q.point.symm.continuous.comp (z.continuous.comp (point P p).continuous)
  arrows := by
    have h := (continuous_raw_iff P p (id : Orbifold.Arrow (atlas P p).Obj → _)).mp continuous_id
    apply (Q.continuous_arrows _).mpr
    exact transfer_continuous a b R h.1 h.2.1 h.2.2
      (fun w => raw_s P p w.hom) (fun w => raw_t P p w.hom)

instance : (compare a b R).base.Full where
  map_surjective f := ⟨backward a b R f,forward_backward a b R f⟩

instance : (compare a b R).base.Faithful where
  map_injective h := Function.LeftInverse.injective (backward_forward a b R) h

theorem induced_arrows : (compare a b R).InducedArrows := by
  intro T _ g hs ht hc
  refine (continuous_raw_iff P p g).mpr ⟨hs,ht,?_⟩
  have h : Continuous (fun t => Q.raw (forward a b R (g t).hom)) :=
    (Q.continuous_arrows _).mp hc
  have e := transfer_continuous b a R.reverse
    ((point P p).continuous.comp hs) ((point P p).continuous.comp ht) h
    (fun t => Q.raw_s _) (fun t => Q.raw_t _)
  change Continuous (fun t => raw P p (backward a b R (forward a b R (g t).hom))) at e
  simp only [backward_forward] at e
  exact e

end Choice
end LeanK6.Divisibility.Algebraic.Fibered
end
