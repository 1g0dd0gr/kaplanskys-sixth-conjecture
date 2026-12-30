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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineMaps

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


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Pull

variable {m : ℕ} (hm : 2 ≤ m) (x : A ⟶ M m)

abbrev curve : SchemeOver := Limits.pullback x (Models.projection hm)
abbrev π : curve hm x ⟶ A := pullback.fst _ _
abbrev total : curve hm x ⟶ C m := pullback.snd _ _

@[reassoc]
theorem square : π hm x ≫ x = total hm x ≫ Models.projection hm :=
  pullback.condition

theorem cartesian : IsPullback (total hm x).left (π hm x).left
    (Models.projection hm).left x.left :=
  ((IsPullback.of_hasPullback x (Models.projection hm)).map (Over.forget _)).flip

theorem proper : IsProper (π hm x).left :=
  MorphismProperty.of_isPullback (P:=@IsProper) (cartesian hm x) (projection_proper hm)

theorem flat : Flat (π hm x).left :=
  MorphismProperty.of_isPullback (P:=@Flat) (cartesian hm x) (Window.projection_flat hm)

theorem locally_finitely_presented : LocallyOfFinitePresentation (π hm x).left :=
  MorphismProperty.of_isPullback (P:=@LocallyOfFinitePresentation) (cartesian hm x)
    (Window.projection_finitely_presented hm)

def mark (i : Option (Fin m)) : A ⟶ curve hm x :=
  pullback.lift (𝟙 A) (x ≫ marking hm i) (by rw [Category.assoc,isSection,Category.comp_id,Category.id_comp])

@[reassoc]
theorem mark_base (i : Option (Fin m)) : mark hm x i ≫ π hm x = 𝟙 A :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem mark_total (i : Option (Fin m)) : mark hm x i ≫ total hm x = x ≫ Models.marking hm i :=
  pullback.lift_snd _ _ _

variable (f : B ⟶ A)

def change : curve hm (f ≫ x) ⟶ curve hm x :=
  pullback.lift (π hm (f ≫ x) ≫ f) (total hm (f ≫ x))
    (by rw [Category.assoc,square])

@[reassoc]
theorem change_base : change hm x f ≫ π hm x = π hm (f ≫ x) ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem change_total : change hm x f ≫ total hm x = total hm (f ≫ x) :=
  pullback.lift_snd _ _ _

theorem pullback_change : IsPullback (π hm (f ≫ x)) (change hm x f) f (π hm x) := by
  refine IsPullback.of_bot ?_ (change_base hm x f).symm
    (IsPullback.of_hasPullback x (Models.projection hm))
  rw [change_total]
  exact IsPullback.of_hasPullback _ _

@[reassoc]
theorem mark_change (i : Option (Fin m)) :
    mark hm (f ≫ x) i ≫ change hm x f = f ≫ mark hm x i := by
  apply pullback.hom_ext
  · change _ ≫ π hm x = _ ≫ π hm x
    rw [Category.assoc,change_base,← Category.assoc,mark_base,Category.id_comp,Category.assoc,
      mark_base,Category.comp_id]
  · change _ ≫ total hm x = _ ≫ total hm x
    rw [Category.assoc,change_total,mark_total,Category.assoc,Category.assoc,mark_total]

end Pull

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
