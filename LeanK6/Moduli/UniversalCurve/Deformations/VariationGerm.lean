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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationBad
public import LeanK6.Moduli.UniversalCurve.Deformations.SocleModel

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


theorem bad_germ (c : Cell F G) (t : PrimeSpectrum c.T.unop)
    (h : c.u.left t ∉ good F G) (b : c.T.unop) (hb : b ∉ t.asIdeal) :
    b * c.gap ≠ 0 := by
  intro e
  let U : (space c.T).left.Opens := PrimeSpectrum.basicOpen b
  obtain ⟨R,l,o,m,k⟩ := Scheme.exists_affine_mem_range_and_range_subset (show t ∈ U from hb)
  obtain ⟨f,g⟩ := send_surjective (overSite (A:=space c.T) l)
  have opened : IsOpenImmersion (send f ≫ c.u).left := by
    rw [g]
    have : IsOpenImmersion (overSite (A:=space c.T) l).left := o
    exact inferInstanceAs (IsOpenImmersion ((overSite (A:=space c.T) l).left ≫ c.u.left))
  have a : IsUnit (f.unop.hom b) := unit_on_open f (by rw [g];exact k)
  let w : Cell F G := ⟨_,_,opened,_,_,_,c.first.restrict f,c.other.restrict f⟩
  have r : w.gap = 0 := by
    change f.unop.hom c.y - f.unop.hom c.x = 0
    rw [← map_sub]
    apply a.mul_left_cancel
    rw [mul_zero,← map_mul]
    exact (congrArg f.unop.hom e).trans (map_zero _)
  apply h
  refine ⟨w,r,?_⟩
  obtain ⟨y,z⟩ := m
  refine ⟨y,?_⟩
  change (send f ≫ c.u).left y = _
  rw [g]
  exact congrArg c.u.left z

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
