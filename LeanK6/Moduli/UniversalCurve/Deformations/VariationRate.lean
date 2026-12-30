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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationGlue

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
variable (k : Parallel F G) (h : Above p u) (r : Has F u b x)

def rate : Y.unop := (d.lift h (domains_cov k r)).choose

theorem on_cell {Z : Site} (f : Z ⟶ Y) (c : Cell F G) (g : Z ⟶ c.T)
    (l : c.b = b) (e : send f ≫ u = send g ≫ c.u) :
    f.unop.hom (d.rate k h r) = g.unop.hom (d.coeff c) :=
  (d.lift h (domains_cov k r)).choose_spec f c g l e

theorem at_cell (c : Cell F G) (g : Y ⟶ c.T) (l : c.b = b) (e : u = send g ≫ c.u) :
    d.rate k h r = g.unop.hom (d.coeff c) := by
  have i : send (𝟙 Y) = 𝟙 _ := (algSpec (CommRingCat.of ℂ)).map_id _
  exact d.on_cell k h r (𝟙 Y) c g l (by rw [i,Category.id_comp,e])

theorem rate_pull (g : Z ⟶ Y) (t : Above p (send g ≫ u))
    (s : Has F (send g ≫ u) b (g.unop.hom x)) :
    d.rate k t s = g.unop.hom (d.rate k h r) := by
  apply Frame.Transport.unique_scalar (domains_cov k s)
  rintro W f ⟨c,l,w,q⟩
  rw [d.on_cell k t s f c w l q]
  exact (d.on_cell k h r (f ≫ g) c w l (by rw [send_comp,Category.assoc,q])).symm

end Direction

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
