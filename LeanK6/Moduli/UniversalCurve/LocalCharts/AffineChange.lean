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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ModelBaseChange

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

namespace Change

variable (p : A ⟶ B) (t : space X ⟶ B)

abbrev source := Limits.pullback p t
abbrev toBase : source p t ⟶ space X := pullback.snd _ _
abbrev original : source p t ⟶ A := pullback.fst _ _

theorem square : original p t ≫ p = toBase p t ≫ t :=
  pullback.condition

theorem cartesian : IsPullback (original p t).left (toBase p t).left p.left t.left :=
  (IsPullback.of_hasPullback p t).map (Over.forget _)

theorem proper [IsProper p.left] : IsProper (toBase p t).left :=
  MorphismProperty.of_isPullback (P:=@IsProper) (cartesian p t) inferInstance

def sectionOf (a : (space X).left ⟶ (source p t).left)
    (h : a ≫ (toBase p t).left = 𝟙 _) : space X ⟶ source p t :=
  Over.homMk a (by rw [← Over.w (toBase p t),← Category.assoc,h,Category.id_comp])

theorem sectionOf_base (a : (space X).left ⟶ (source p t).left)
    (h : a ≫ (toBase p t).left = 𝟙 _) :
    sectionOf p t a h ≫ toBase p t = 𝟙 _ := over_ext h

end Change

namespace Comparison

open Change

variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p) (hm : 2 ≤ m)
variable (t : space X ⟶ B) (d : Data m X.unop) (e : R.base t = global d)

include e in
theorem reads : t ≫ R.classifier hm = FamilyOf.base hm d := by
  apply (classify hm X).injective
  rw [R.base_test,e,FamilyOf.base,Equiv.apply_symm_apply]

def onChange : Change.source p t ⟶ FamilyOf.curve hm d :=
  pullback.lift (toBase p t) (original p t ≫ R.universal hm) (by
    rw [← R.reads hm t d e,← Category.assoc,← Change.square,Category.assoc,R.square,
      Category.assoc])

theorem onChange_base : R.onChange hm t d e ≫ FamilyOf.π hm d = toBase p t :=
  pullback.lift_fst _ _ _

theorem onChange_total :
    R.onChange hm t d e ≫ FamilyOf.total hm d = original p t ≫ R.universal hm :=
  pullback.lift_snd _ _ _

theorem onChange_original :
    R.onChange hm t d e ≫ FamilyOf.transfer hm d (R.classifier hm) t (R.reads hm t d e) =
      original p t ≫ R.morphism hm := by
  apply pullback.hom_ext
  · change _ ≫ Pull.π hm _ = _ ≫ Pull.π hm _
    rw [Category.assoc,FamilyOf.transfer_base,← Category.assoc,R.onChange_base,← Change.square,
      Category.assoc,R.over]
  · change _ ≫ Pull.total hm _ = _ ≫ Pull.total hm _
    rw [Category.assoc,FamilyOf.transfer_total,R.onChange_total,Category.assoc (original p t)
      (R.morphism hm),R.total]

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
