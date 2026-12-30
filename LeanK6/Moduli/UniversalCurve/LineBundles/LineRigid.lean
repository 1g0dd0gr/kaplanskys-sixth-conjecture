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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineRigidPolynomial
public import LeanK6.Moduli.UniversalCurve.StableFamilies.MapsOfLines

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.ProjectiveLine

open Universal AlgebraicGeometry

theorem rigid {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (e : line (spec K) ≅ line (spec K)) (hb : e.hom ≫ proj (spec K) = proj (spec K))
    (h0 : Geometry.constant (PLine.affine (0:K)) ≫ e.hom = Geometry.constant (PLine.affine (0:K)))
    (h1 : Geometry.constant (PLine.affine (1:K)) ≫ e.hom = Geometry.constant (PLine.affine (1:K)))
    (hi : Geometry.constant (PLine.infinity (R:=K)) ≫ e.hom =
      Geometry.constant (PLine.infinity (R:=K))) : e.hom = 𝟙 _ := by
  have : IsProper (proj (spec K)).left := FamilyOf.proper (X:=spec K) le_rfl (standard K)
  have h (z : PLine K) : Geometry.constant z ≫ e.hom = Geometry.constant z := by
    rcases PLine.cases z with ⟨x,rfl⟩|rfl
    · exact Fixing.fixes_finite e hb hi h0 h1 x
    exact hi
  apply over_ext
  apply Geometry.ext_line (proj (spec K)).left
  · exact congrArg (fun u : line (spec K) ⟶ space (spec K) => u.left) hb
  · exact Category.id_comp _
  intro z
  exact congrArg (fun u : space (spec K) ⟶ line (spec K) => u.left)
    ((h z).trans (Category.comp_id _).symm)

end Models.ProjectiveLine

end LeanK6.Divisibility.RootAlgebra.Ratios
end
