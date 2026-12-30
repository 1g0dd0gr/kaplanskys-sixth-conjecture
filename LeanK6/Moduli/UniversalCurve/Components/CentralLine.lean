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

public import LeanK6.Moduli.UniversalCurve.Representability.Median
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Screens

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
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

variable (D : Distance m)

def normalize : Relative (S:=spec K) (standard K) d where
  eval f p := component d f.unop.hom.toRingHom (median d D)
    ((turn d f.unop.hom.toRingHom D).symm (ProjectiveLine.coordinate _ p))
  natural f g p := by
    rw [component_map,turn_map,← ProjectiveLine.coordinate_map]
    rfl

def central : line (spec K) ⟶ Geometry.curve hm d :=
  FamilyOf.morphism (X:=spec K) le_rfl hm (standard K) d (normalize d D)

theorem central_over : central hm d D ≫ π hm d = proj (spec K) :=
  FamilyOf.over (X:=spec K) le_rfl hm (standard K) d (normalize d D)

theorem central_point (f : Y ⟶ spec K) (z : PLine Y.unop) :
    (ofPair f z).val ≫ central hm d D =
      FamilyOf.raw (X:=spec K) hm d f (component d f.unop.hom.toRingHom (median d D)
        ((turn d f.unop.hom.toRingHom D).symm z)) := by
  unfold central
  apply FamilyOf.from_line (X:=spec K) (Y:=Y) hm d (normalize d D) f z _
  unfold normalize
  dsimp only
  rw [Equiv.apply_symm_apply]

theorem central_id : central hm d D ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne = 𝟙 _ := by
  apply line_ext
  intro Y f z
  rw [← Category.assoc,central_point,FamilyOf.project_at,Category.comp_id]
  exact congrArg (fun w => (ofPair f w).val)
    ((turn d f.unop.hom.toRingHom D).apply_symm_apply z)

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
