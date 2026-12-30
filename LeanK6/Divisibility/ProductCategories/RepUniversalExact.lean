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
public import LeanK6.Divisibility.ProductCategories.RepUniversalSplit
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

open LeanK6.Statements.Fusion
variable {k : Type} [Field k] [Linear k C] {S : Type} [Fintype S] (A : Simples k C S)

namespace SplitCokernel
variable {X Y : C} {f g : X ⟶ Y} (c : SplitCokernel (f - g))

theorem commutes : f ≫ c.π = g ≫ c.π := by
  apply sub_eq_zero.mp
  rw [← sub_comp, c.condition]

def colimit : IsColimit (Cofork.ofπ c.π c.commutes) := by
  refine Cofork.IsColimit.mk _ (fun t => c.s ≫ t.π) ?_ ?_
  · intro t
    change c.π ≫ c.s ≫ t.π = t.π
    rw [← Category.assoc, c.projection, sub_comp, Category.id_comp, Category.assoc,
      sub_comp, t.condition, sub_self, comp_zero, sub_zero]
  · intro t m hm
    change c.π ≫ m = t.π at hm
    rw [← hm, ← Category.assoc, c.section_π]
    exact (Category.id_comp m).symm

def map (F : C ⥤ D) [F.Additive] : SplitCokernel (F.map f - F.map g) where
  Q := F.obj c.Q
  π := F.map c.π
  s := F.map c.s
  t := F.map c.t
  condition := by rw [← F.map_sub, ← F.map_comp, c.condition, F.map_zero]
  section_π := by rw [← F.map_comp, c.section_π, F.map_id]
  projection := by rw [← F.map_comp, c.projection, F.map_sub, F.map_id, F.map_comp, F.map_sub]

include c in
theorem preserves (F : C ⥤ D) [F.Additive] : PreservesColimit (parallelPair f g) F :=
  preservesColimit_of_preserves_colimit_cocone c.colimit
    ((isColimitMapCoconeCoforkEquiv F c.commutes).symm (c.map F).colimit)

end SplitCokernel

variable [HasFiniteBiproducts C]
include A

theorem coequalizers : HasCoequalizers C := by
  have h : ∀ {X Y : C} {f g : X ⟶ Y}, HasColimit (parallelPair f g) := by
    intro X Y f g
    obtain ⟨c⟩ := splitCokernel A (f - g)
    exact ⟨⟨_, c.colimit⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair C

theorem finiteColimits : HasFiniteColimits C := by
  have := coequalizers A
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

theorem rightExact (F : C ⥤ D) [F.Additive] : PreservesFiniteColimits F := by
  have := coequalizers A
  have h : PreservesColimitsOfShape WalkingParallelPair F := by
    constructor
    intro K
    let f := K.map WalkingParallelPairHom.left
    let g := K.map WalkingParallelPairHom.right
    obtain ⟨c⟩ := splitCokernel A (f - g)
    have := c.preserves F
    exact preservesColimit_of_iso_diagram F (diagramIsoParallelPair K).symm
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts F

end LeanK6.Divisibility.ProductCenter.Universal
end
