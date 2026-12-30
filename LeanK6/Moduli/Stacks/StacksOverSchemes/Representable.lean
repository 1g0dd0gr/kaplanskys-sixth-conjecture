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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.RepresentableLaws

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

structure Representable (X : Space.{u,v}) extends Diagonal X where
  dim : ℕ
  objects : Smooth U dim
  arrows : Smooth R dim
  source : Etale s
  target : Etale t
  diagonal : FiniteDiagonal s t
  proper : ProperByValuations s t

variable {X : Space.{u,v}} {P : Presentation}

namespace Representable

variable (D : Representable X)

def presentation : Presentation where
  toOperations := D.toDiagonal.operations
  laws := D.toDiagonal.laws
  dim := D.dim
  objects := D.objects
  arrows := D.arrows
  source := D.source
  target := D.target
  diagonal := D.diagonal
  proper := D.proper

def chart : Chart D.presentation X where
  atlas := D.a
  equiv := D.equiv
  identity x := (D.toDiagonal.e_app x).symm
  composition f g := (D.toDiagonal.mul_encode f g _).symm
  natural := D.natural

@[simp] theorem chart_atlas : D.chart.atlas = D.a := rfl

end Representable

namespace Chart

variable (c : Chart P X)

def representable : Representable X where
  U := P.U
  R := P.R
  a := c.atlas
  s := P.s
  t := P.t
  equiv := c.equiv
  natural := c.natural
  dim := P.dim
  objects := P.objects
  arrows := P.arrows
  source := P.source
  target := P.target
  diagonal := P.diagonal
  proper := P.proper

variable {K : Type} [CommRing K] [Algebra ℂ K]

theorem presentation_identity (x : P.U.Pt K) :
    c.representable.presentation.e.app x = P.e.app x :=
  (c.representable.toDiagonal.e_app x).trans (c.identity x)

theorem presentation_inverse (r : P.R.Pt K) :
    c.representable.presentation.i.app r = P.i.app r := by
  obtain ⟨_,_,f,rfl⟩ := c.representable.toDiagonal.encoded r
  exact (c.representable.toDiagonal.i_encode f).trans (c.encode_inv f)

theorem presentation_product (r q : P.R.Pt K) (h : P.t.app r = P.s.app q) :
    c.representable.presentation.mul r q h = P.mul r q h := by
  obtain ⟨_,_,_,f,g,rfl,rfl⟩ := c.representable.toDiagonal.composable r q h
  exact (c.representable.toDiagonal.mul_encode f g h).trans (c.composition f g)

end Chart

end LeanK6.Divisibility.Algebraic.Fibered
end
