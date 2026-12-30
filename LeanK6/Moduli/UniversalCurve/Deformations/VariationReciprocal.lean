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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationRate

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

variable {K : Type} [Field K] [Algebra ℂ K]
variable {a : space (spec K) ⟶ A}

theorem point_cell (k : Parallel F G) {x : K} (r : Has F a b x) :
    ∃ (c : Cell F G) (f : spec K ⟶ c.T), c.b = b ∧ a = send f ≫ c.u := by
  obtain ⟨c,h,l⟩ := k.near _ b (r.mem (IsLocalRing.closedPoint K))
  obtain ⟨f,e⟩ := open_lift c.u a (by
    rintro _ ⟨z,rfl⟩
    rw [show z = IsLocalRing.closedPoint K from Subsingleton.elim (α:=PrimeSpectrum K) _ _]
    exact h)
  exact ⟨c,f,l,e⟩

namespace Direction
variable [IsLocalRing X.unop] [Flat p.left] (d : Direction p F G)
variable (k : Parallel F G) (h : Above p a)

theorem reciprocal (x y : K) (r : Has F a false x) (s : Has F a true y) (u : a ≫ F = a ≫ G) :
    d.rate k h r + x ^ 2 * d.rate k h s = 0 := by
  obtain ⟨c,f,l,e⟩ := point_cell k r
  obtain ⟨w,g,m,q⟩ := point_cell k s
  have j := c.first.restrict f
  have i := c.other.restrict f
  rw [← e,l] at j i
  have v := d.opposite c w f g (e.symm.trans q) (e ▸ h) l m
  rw [d.at_cell k h r c f l e,d.at_cell k h s w g m q,v,map_neg,map_mul,
    j.unique r,i.unique (r.change u)]
  change -(x*x) * _ + x^2 * _ = 0
  rw [sq,neg_mul,neg_add_cancel]

end Direction

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
