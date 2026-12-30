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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationCompare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

namespace Direction
variable [IsLocalRing X.unop] [Flat p.left] (d : Direction p F G)
variable (c e : Cell F G) (f : Y ⟶ c.T) (g : Y ⟶ e.T) (k : send f ≫ c.u = send g ≫ e.u)
  (h : Above p (send f ≫ c.u))
include k h

theorem same (l : c.b = e.b) : f.unop.hom (d.coeff c) = g.unop.hom (d.coeff e) := by
  rw [← one_mul (g.unop.hom (d.coeff e)),← map_one f.unop.hom]
  apply d.compare c e f g k h
  intro w a b ha hb
  have u := c.first.restrict a
  have v := c.other.restrict a
  rw [← ha,l,hb] at u v
  rw [map_one,one_mul,Cell.gap,Cell.gap,map_sub,map_sub,
    u.unique (e.first.restrict b),v.unique (e.other.restrict b)]

theorem opposite (l : c.b = false) (m : e.b = true) :
    f.unop.hom (d.coeff c) =
      f.unop.hom (-(c.x * c.y)) * g.unop.hom (d.coeff e) := by
  apply d.compare c e f g k h
  intro w a b ha hb
  have u := c.first.restrict a
  have v := c.other.restrict a
  have s := e.first.restrict b
  have t := e.other.restrict b
  rw [← ha,l,hb] at u v
  rw [m] at s t
  have j := u.both s
  have i := v.both t
  rw [Cell.gap,Cell.gap,map_sub,map_sub,map_neg,map_mul]
  linear_combination a.unop.hom c.x * i - a.unop.hom c.y * j

end Direction

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
