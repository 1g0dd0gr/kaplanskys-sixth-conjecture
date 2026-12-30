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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationMutual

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

theorem compare (r : c.T.unop)
    (cond : ∀ (w : Cell F G) (a : w.T ⟶ c.T) (b : w.T ⟶ e.T), w.u = send a ≫ c.u →
      w.u = send b ≫ e.u → a.unop.hom c.gap = a.unop.hom r * b.unop.hom e.gap) :
    f.unop.hom (d.coeff c) = f.unop.hom r * g.unop.hom (d.coeff e) := by
  apply Frame.Transport.unique_scalar (c.common_lift e f g k)
  rintro Z u ⟨w,⟨⟨a,ha⟩,⟨b,hb⟩⟩,v,hv⟩
  have af : u ≫ f = v ≫ a := by
    apply cancel c.u
    rw [send_comp,send_comp,Category.assoc,Category.assoc,← ha,hv]
  have bg : u ≫ g = v ≫ b := by
    apply cancel e.u
    rw [send_comp,send_comp,Category.assoc,Category.assoc,← hb,← k,hv]
  have onV := h.restrict u
  rw [hv] at onV
  have l : Flat (w.u ≫ p).left :=
    inferInstanceAs (Flat (w.u.left ≫ p.left))
  have z := cond w a b ha hb
  rw [d.along c,d.along e,← ha,← hb] at z
  have r' := d.evaluate onV l
    (s:=a.unop.hom (d.coeff c) - a.unop.hom r * b.unop.hom (d.coeff e)) (by
      rw [mul_sub,z,mul_left_comm (a.unop.hom r),sub_self])
  rw [map_sub,map_mul,sub_eq_zero] at r'
  rw [map_mul]
  change (u ≫ f).unop.hom _ = (u ≫ f).unop.hom _ * (u ≫ g).unop.hom _
  rw [af,bg]
  exact r'

end Direction

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
