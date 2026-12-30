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

theorem project_mark (D : Distance m) (i : Option (Fin m)) :
    mark hm d i ≫ projectTo hm d D.ne =
      (ofPair (𝟙 X) (PLine.mk (Components.coordinate (Data.Moving.marked d i) D.ne))).val := by
  have t := project_at hm d D.ne (𝟙 X)
    (Data.Moving.point (Data.Moving.marked (imageOf d (𝟙 X)) i))
  rw [raw_mark] at t
  conv_lhs at t => rw [show send (𝟙 X) = 𝟙 _ from (algSpec (CommRingCat.of ℂ)).map_id _,Category.id_comp]
  exact t

theorem project_triple (D : Distance m) (i : Option (Fin m))
    (h : i = some D.a ∨ i = some D.b ∨ i = none) :
    mark hm d i ≫ projectTo hm d D.ne = mark hm d' i ≫ projectTo hm d' D.ne := by
  rw [project_mark hm d D,project_mark hm d' D]
  apply congrArg Subtype.val
  apply congrArg (ofPair (𝟙 X))
  apply PLine.eq.mpr
  rcases h with rfl|rfl|rfl
  · change d.num D.a D.a D.b * d'.den D.a D.a D.b =
      d'.num D.a D.a D.b * d.den D.a D.a D.b
    rw [d.zero,d'.zero,zero_mul,zero_mul]
  · change d.num D.a D.b D.b * d'.den D.a D.b D.b =
      d'.num D.a D.b D.b * d.den D.a D.b D.b
    rw [d.one D.ne,d'.one D.ne,mul_comm]
  · rfl

theorem rel_of_project (h : ∀ (D : Distance m) (i : Option (Fin m)),
    mark hm d i ≫ projectTo hm d D.ne = mark hm d' i ≫ projectTo hm d' D.ne) :
    d.Rel d' := by
  intro i k j
  by_cases g : i = j
  · subst j
    rw [d.diag,d'.diag,zero_mul,zero_mul]
  have e := h ⟨i,j,g⟩ (some k)
  rw [project_mark hm d ⟨i,j,g⟩,project_mark hm d' ⟨i,j,g⟩] at e
  exact PLine.eq.mp ((ofPair (𝟙 X)).injective (Subtype.ext e))

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
