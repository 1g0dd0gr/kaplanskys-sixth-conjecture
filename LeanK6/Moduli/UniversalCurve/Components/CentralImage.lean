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

public import LeanK6.Moduli.UniversalCurve.Components.CentralLine
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Image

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

theorem back_to_branch :
    (central hm d D ≫ screen hm d (median d D)) ≫ branch hm d (median d D) =
      central hm d D := by
  apply line_ext
  intro Y f z
  rw [← Category.assoc,← Category.assoc,central_point,screen_point,at_component,branch_point]

theorem back_to_central :
    (branch hm d (median d D) ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne) ≫ central hm d D =
      branch hm d (median d D) := by
  apply line_ext
  intro Y f z
  rw [← Category.assoc,← Category.assoc,branch_point,FamilyOf.project_at,central_point]
  exact congrArg (fun w => FamilyOf.raw (X:=spec K) hm d f
    (component d f.unop.hom.toRingHom (median d D) w))
    ((turn d f.unop.hom.toRingHom D).symm_apply_apply z)

theorem central_range :
    Set.range (central hm d D).left = locus hm d (median d D) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have k := congrArg (fun q : line (spec K) ⟶ Geometry.curve hm d => q.left x)
      (back_to_branch hm d D)
    exact ⟨(central hm d D ≫ screen hm d (median d D)).left x,k⟩
  · rintro _ ⟨x,rfl⟩
    have k := congrArg (fun q : line (spec K) ⟶ Geometry.curve hm d => q.left x)
      (back_to_central hm d D)
    exact ⟨(branch hm d (median d D) ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne).left x,k⟩

theorem central_cover [IsAlgClosed K] (x : (Geometry.curve hm d).left) :
    ∃ E, x ∈ Set.range (central hm d E).left := by
  obtain ⟨V,h⟩ := joint hm d x
  obtain ⟨E,rfl⟩ := median_surjective d V
  exact ⟨E,(central_range hm d E).symm ▸ h⟩

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
