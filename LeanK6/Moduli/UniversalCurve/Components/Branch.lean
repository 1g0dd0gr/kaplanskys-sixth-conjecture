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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Direction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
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


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

abbrev curve := FamilyOf.curve (X:=spec K) hm d
abbrev π : Geometry.curve hm d ⟶ space (spec K) := FamilyOf.π (X:=spec K) hm d

def parametrize : Relative (S:=spec K) (standard K) d where
  eval f p := component d f.unop.hom.toRingHom V (ProjectiveLine.coordinate _ p)
  natural f g p :=
    (component_map d f.unop.hom.toRingHom V g.unop.hom.toRingHom _).trans
      (congrArg (component d (g ≫ f).unop.hom.toRingHom V)
        (coordinate_map _ g.unop.hom.toRingHom p).symm)

def branch : line (spec K) ⟶ Geometry.curve hm d :=
  FamilyOf.morphism (X:=spec K) le_rfl hm (standard K) d (parametrize d V)

theorem closed : IsClosedImmersion (branch hm d V).left := by
  apply FamilyOf.closed (X:=spec K) le_rfl hm (standard K) d (parametrize d V)
  intro Y f
  exact (component d f.unop.hom.toRingHom V).injective.comp (ProjectiveLine.coordinate _).injective

theorem branch_base : branch hm d V ≫ π hm d = proj (spec K) :=
  FamilyOf.over (X:=spec K) le_rfl hm (standard K) d (parametrize d V)

theorem branch_point (f : Y ⟶ spec K) (z : PLine Y.unop) :
    (ofPair f z).val ≫ branch hm d V =
      FamilyOf.raw (X:=spec K) hm d f (component d f.unop.hom.toRingHom V z) := by
  unfold branch
  apply FamilyOf.from_line (X:=spec K) (Y:=Y) hm d (parametrize d V) f z _
  exact congrArg (component d f.unop.hom.toRingHom V)
      ((ProjectiveLine.coordinate (imageOf (S:=spec K) (standard K) f)).apply_symm_apply z)

def screen : Geometry.curve hm d ⟶ line (spec K) :=
  FamilyOf.projectTo (X:=spec K) hm d (anchors V).ne

theorem screen_point (f : Y ⟶ spec K) (p : Data.Curve (imageOf (S:=spec K) d f)) :
    FamilyOf.raw (X:=spec K) hm d f p ≫ screen hm d V =
      (ofPair f (position d f.unop.hom.toRingHom V p)).val := by
  unfold screen Components.position
  exact FamilyOf.project_at (X:=spec K) hm d (anchors V).ne f p

theorem screen_base : screen hm d V ≫ proj (spec K) = π hm d :=
  FamilyOf.project_base (X:=spec K) hm d (anchors V).ne

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
