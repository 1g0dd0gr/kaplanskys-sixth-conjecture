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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.SchemeMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


namespace Atlas

variable (P Q : Atlas F) (c : Presieve.IsSheaf etaleTopology F)
variable (d : P.Covers) (e : Q.Covers)

theorem inv_natural (x : F.obj (op X)) (f : Y ⟶ X) :
    (P.represent c d Y).symm (F.map f.op x) = send f ≫ (P.represent c d X).symm x := by
  apply (P.represent c d Y).injective
  rw [P.represent_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def change : P.scheme ⟶ Q.scheme :=
  P.byPoints (fun {X} u => (Q.represent c e X).symm (P.represent c d X u))
    (by intro X Y u f; rw [P.represent_natural,Q.inv_natural])

theorem change_points (u : space X ⟶ P.scheme) :
    Q.represent c e X (u ≫ P.change Q c d e) = P.represent c d X u := by
  rw [change,byPoints_apply,Equiv.apply_symm_apply]
  intro X Y u f
  rw [P.represent_natural,Q.inv_natural]

theorem change_inv : P.change Q c d e ≫ Q.change P c e d = 𝟙 _ := by
  apply P.maps_ext
  intro i
  apply (P.represent c d _).injective
  rw [← Category.assoc,Q.change_points,P.change_points,Category.comp_id]

def changeOfAtlas : P.scheme ≅ Q.scheme where
  hom := P.change Q c d e
  inv := Q.change P c e d
  hom_inv_id := P.change_inv Q c d e
  inv_hom_id := Q.change_inv P c e d

theorem classify_piece (i : P.I) (u : X ⟶ P.U i) :
    Q.represent c e X (send u ≫ P.into i ≫ (P.changeOfAtlas Q c d e).hom) = P.point i u := by
  change Q.represent c e X (send u ≫ P.into i ≫ P.change Q c d e) = _
  rw [← Category.assoc,P.change_points,P.represent_chart]

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
