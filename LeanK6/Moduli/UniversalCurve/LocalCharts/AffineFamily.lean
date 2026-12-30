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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.AlongMaps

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

namespace FamilyOf

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : Data m X.unop) (e : Data n X.unop)

def base : space X ⟶ M m := (classify hm X).symm (global d)

abbrev curve := Pull.curve hm (base hm d)
abbrev π : curve hm d ⟶ space X := Pull.π hm (base hm d)
abbrev mark := Pull.mark hm (base hm d)

theorem along (f : Y ⟶ X) :
    classify hm Y (send f ≫ base hm d) = global (imageOf d f) := by
  rw [classify_natural,base,Equiv.apply_symm_apply,pull_global]

def points (f : Y ⟶ X) : At (π hm d) f ≃ AffineFiber (S:=Y) (imageOf d f) :=
  Pull.test hm (base hm d) (send f) (along hm d f)

theorem points_pull (f : Y ⟶ X) (u : At (π hm d) f) (g : Z ⟶ Y) :
    points hm d (g ≫ f) (u.pull g) = transport g (points hm d f u) := by
  apply Subtype.ext
  change sections hm Z ((send g ≫ u.val) ≫ Pull.total hm (base hm d)) =
    Universal.restrict g (sections hm Y (u.val ≫ Pull.total hm (base hm d)))
  rw [Category.assoc,natural]

def marked (f : Y ⟶ X) (i : Option (Fin m)) : At (π hm d) f :=
  ⟨send f ≫ mark hm d i,by rw [Category.assoc,mark,Pull.mark_base,Category.comp_id]⟩

theorem points_marked (f : Y ⟶ X) (i : Option (Fin m)) :
    points hm d f (marked hm d f i) = Universal.point (global (imageOf d f)) i :=
  Pull.test_mark _ _ _ _ _

theorem proper : IsProper (π hm d).left := Pull.proper _ _
theorem flat : Flat (π hm d).left := Pull.flat _ _
theorem lfp : LocallyOfFinitePresentation (π hm d).left := Pull.locally_finitely_presented _ _

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
