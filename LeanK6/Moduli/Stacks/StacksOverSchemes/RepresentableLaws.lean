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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.RepresentableOperations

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

theorem se (u : D.U.Pt K) : D.s.app (D.operations.e.app u) = u :=
  (congrArg D.s.app (D.e_app u)).trans (D.start _)

theorem te (u : D.U.Pt K) : D.t.app (D.operations.e.app u) = u :=
  (congrArg D.t.app (D.e_app u)).trans (D.stop _)

theorem si (r : D.R.Pt K) : D.s.app (D.operations.i.app r) = D.t.app r :=
  (congrArg D.s.app (D.i_app r)).trans (D.start (inv (D.decode r rfl rfl)))

theorem ti (r : D.R.Pt K) : D.t.app (D.operations.i.app r) = D.s.app r :=
  (congrArg D.t.app (D.i_app r)).trans (D.stop (inv (D.decode r rfl rfl)))

theorem sm (r q : D.R.Pt K) (h : D.t.app r = D.s.app q) :
    D.s.app (D.operations.mul r q h) = D.s.app r :=
  (congrArg D.s.app (D.mul_app r q h)).trans (D.start (D.decode r rfl rfl ≫ D.decode q h.symm rfl))

theorem tm (r q : D.R.Pt K) (h : D.t.app r = D.s.app q) :
    D.t.app (D.operations.mul r q h) = D.t.app q :=
  (congrArg D.t.app (D.mul_app r q h)).trans (D.stop (D.decode r rfl rfl ≫ D.decode q h.symm rfl))

theorem left (r : D.R.Pt K) :
    D.operations.mul (D.operations.e.app (D.s.app r)) r (D.te _) = r := by
  let f := D.decode r rfl rfl
  exact (D.mul_of (𝟙 _) f (D.e_app _).symm (D.encode_decode _ _ _) _).trans
    ((congrArg D.encode (Category.id_comp f)).trans (D.encode_decode _ _ _))

theorem right (r : D.R.Pt K) :
    D.operations.mul r (D.operations.e.app (D.t.app r)) (D.se _).symm = r := by
  let f := D.decode r rfl rfl
  exact (D.mul_of f (𝟙 _) (D.encode_decode _ _ _) (D.e_app _).symm _).trans
    ((congrArg D.encode (Category.comp_id f)).trans (D.encode_decode _ _ _))

theorem left_inv (r : D.R.Pt K) :
    D.operations.mul (D.operations.i.app r) r (D.ti r) =
      D.operations.e.app (D.t.app r) := by
  let f := D.decode r rfl rfl
  exact (D.mul_of (inv f) f (D.i_app r).symm (D.encode_decode _ _ _) _).trans
    ((congrArg D.encode (IsIso.inv_hom_id f)).trans (D.e_app _).symm)

theorem right_inv (r : D.R.Pt K) :
    D.operations.mul r (D.operations.i.app r) (D.si r).symm =
      D.operations.e.app (D.s.app r) := by
  let f := D.decode r rfl rfl
  exact (D.mul_of f (inv f) (D.encode_decode _ _ _) (D.i_app r).symm _).trans
    ((congrArg D.encode (IsIso.hom_inv_id f)).trans (D.e_app _).symm)

theorem assoc (r q p : D.R.Pt K) (h : D.t.app r = D.s.app q) (k : D.t.app q = D.s.app p) :
    D.operations.mul (D.operations.mul r q h) p ((D.tm r q h).trans k) =
      D.operations.mul r (D.operations.mul q p k) (h.trans (D.sm q p k).symm) := by
  obtain ⟨x,y,z,w,f,g,l,rfl,rfl,rfl⟩ := D.triple r q p h k
  exact (D.mul_of (f ≫ g) l (D.mul_encode f g h).symm rfl _).trans
    ((congrArg D.encode (Category.assoc f g l)).trans
      (D.mul_of f (g ≫ l) rfl (D.mul_encode g l k).symm _).symm)

theorem laws (K : Type) [CommRing K] [Algebra ℂ K] : GroupoidLaws D.operations K where
  se := D.se
  te := D.te
  si := D.si
  ti := D.ti
  sm := D.sm
  tm := D.tm
  left := D.left
  right := D.right
  left_inv := D.left_inv
  right_inv := D.right_inv
  assoc := D.assoc

end Diagonal

end LeanK6.Divisibility.Algebraic.Fibered
end
