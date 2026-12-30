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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionUnique
public import LeanK6.Moduli.UniversalCurve.StableFamilies.RawClass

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

namespace FamilyOf

open ProjectiveLine
variable {m : ℕ} (hm : 2 ≤ m) (d d' : Data m X.unop)

open Data.Moving
variable (f : Y ⟶ X)

theorem read_project (p : Data.Moving (imageOf d f)) (p' : Data.Moving (imageOf d' f))
    (D : Distance m) :
    raw hm d f (point p) ≫ projectTo hm d D.ne =
      raw hm d' f (point p') ≫ projectTo hm d' D.ne ↔
    (Components.coordinate p D.ne).Agree (Components.coordinate p' D.ne) := by
  rw [project_at,project_at,Components.eval_point,Components.eval_point,← PLine.eq]
  exact ⟨fun e => (ofPair f).injective (Subtype.ext e),
    fun e => congrArg (fun w => (ofPair f w).val) e⟩

theorem read_total (p : Data.Moving (imageOf d f)) (p' : Data.Moving (imageOf d' f)) :
    raw hm d f (point p) ≫ total hm d = raw hm d' f (point p') ≫ total hm d' ↔
      (imageOf d f).Rel (imageOf d' f) ∧ (∀ D : Distance m,
        raw hm d f (point p) ≫ projectTo hm d D.ne =
        raw hm d' f (point p') ≫ projectTo hm d' D.ne) := by
  rw [← (classify (Models.next hm) Y).injective.eq_iff,classify_raw,classify_raw,
    global_iff,augment_iff]
  exact and_congr_right fun _ => ⟨fun h D => (read_project hm d d' f p p' D).mpr (h D.ne),
    fun h i j l => (read_project hm d d' f p p' ⟨i,j,l⟩).mp (h ⟨i,j,l⟩)⟩

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
