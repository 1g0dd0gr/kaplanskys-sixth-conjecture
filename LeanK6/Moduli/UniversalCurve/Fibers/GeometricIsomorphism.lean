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

public import LeanK6.Moduli.UniversalCurve.Fibers.GeometricRatios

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

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

theorem geom_eq (hm : 2 ≤ m) (d d' : Data m K) (e : Geometry.curve hm d ≅ Geometry.curve hm d')
    (hb : e.hom ≫ Geometry.π hm d' = Geometry.π hm d)
    (hs : ∀ i, FamilyOf.mark (X:=spec K) hm d i ≫ e.hom = FamilyOf.mark (X:=spec K) hm d' i) :
    d.Rel d' :=
  ((Geometry.canonicalTree hm d).compare (Geometry.canonicalTree hm d') e hb hs).relation

theorem geom_rigid (hm : 2 ≤ m) (d : Data m K) (e : Geometry.curve hm d ≅ Geometry.curve hm d)
    (hb : e.hom ≫ Geometry.π hm d = Geometry.π hm d)
    (hs : ∀ i, FamilyOf.mark (X:=spec K) hm d i ≫ e.hom = FamilyOf.mark (X:=spec K) hm d i) :
    e.hom = 𝟙 _ := by
  let G := Geometry.canonicalTree hm d
  let L := G.compare G e hb hs
  refine G.ext ?_
  intro V
  have l : L.v V = V := Subtype.ext (L.vertex V)
  rw [← L.commutes,L.component_id,l,Category.id_comp,Category.comp_id]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
