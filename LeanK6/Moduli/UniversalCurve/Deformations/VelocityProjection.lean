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

public import LeanK6.Moduli.UniversalCurve.Deformations.Velocity
public import LeanK6.Moduli.UniversalCurve.Components.CentralImage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 95000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.Velocity

open Universal ProjectiveLine Components Geometry

variable {K : Type} [Field K] [Algebra ℂ K]


variable {m : ℕ} (hm : 2 ≤ m) (d : Data m K) (D : Distance m)

local notation "F" => FamilyOf.projectTo (X:=spec K) hm d D.ne

theorem projects_constant (V : Vtx d) (h : V ≠ median d D) :
    ∃ w : PLine K, branch hm d V ≫ F = proj (spec K) ≫ Geometry.constant w := by
  by_cases k : V.val ⊆ (median d D).val
  · have j := ssubset_of_subset_of_ne k (fun t => h (Subtype.ext t))
    refine ⟨PLine.affine (Data.Field.screen d D.a D.b (first V)),?_⟩
    apply line_ext (spec K)
    intro Y f z
    rw [← Category.assoc,branch_point,FamilyOf.project_at (X:=spec K) hm d D.ne f,eval_strict d f.unop.hom.toRingHom V z D.ne j,
      ← Category.assoc,(ofPair f z).property,Geometry.send_constant,PLine.map_affine]
  refine ⟨PLine.infinity,?_⟩
  apply line_ext (spec K)
  intro Y f z
  rw [← Category.assoc,branch_point,FamilyOf.project_at (X:=spec K) hm d D.ne f,eval_outside d f.unop.hom.toRingHom V z D.ne k,
    ← Category.assoc,(ofPair f z).property,Geometry.send_constant,PLine.map_infinity]

end Models.Velocity

end LeanK6.Divisibility.RootAlgebra.Ratios
end
