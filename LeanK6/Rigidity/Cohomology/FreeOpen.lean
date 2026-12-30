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

public import LeanK6.Rigidity.Cohomology.DirectImage
public import Mathlib.CategoryTheory.Adjunction.Whiskering

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The free abelian sheaf of an open represents evaluation there. -/
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 42000
set_option synthInstance.maxSize 840
set_option maxRecDepth 5000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev freeOpenFunctor (X : Type u) [TopologicalSpace X] : Opens X ⥤ Sh X :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf _ _

abbrev FreeOpen (U : Opens X) := (freeOpenFunctor X).obj U

abbrev freeAdj (X : Type u) [TopologicalSpace X] :=
  (AddCommGrpCat.adj.{u}.whiskerRight (Opens X)ᵒᵖ).comp
    (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u})

def openEquiv (U : Opens X) (F : Sh X) : (FreeOpen U ⟶ F) ≃ Sec F U :=
  ((freeAdj X).homEquiv (yoneda.obj U) F).trans yonedaEquiv

theorem openEquiv_natural {F G : Sh X} {U : Opens X} (f : F ⟶ G) (t : FreeOpen U ⟶ F) :
    openEquiv U G (t ≫ f) = f.hom.app (op U) (openEquiv U F t) := by
  change yonedaEquiv ((freeAdj X).homEquiv (yoneda.obj U) G (t ≫ f)) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

theorem openEquiv_res {U V : Opens X} (h : U ≤ V) {F : Sh X} (t : FreeOpen V ⟶ F) :
    openEquiv U F ((freeOpenFunctor X).map (homOfLE h) ≫ t) = res F h (openEquiv V F t) := by
  let L := (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  change yonedaEquiv ((freeAdj X).homEquiv (yoneda.obj U) F
    (L.map (yoneda.map (homOfLE h)) ≫ t)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality ((freeAdj X).homEquiv (yoneda.obj V) F t) (homOfLE h)).symm

end LeanK6.PeriodMaps.Sphere.Geo.Derived
