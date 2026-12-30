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

public import LeanK6.Moduli.RootStacks.Ratios.Sheaf
public import LeanK6.Moduli.RootStacks.AnalyticComparison.FiniteCover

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


structure Atlas (F : Siteᵒᵖ ⥤ Type 1) where
  I : Type
  U : I → Site
  point : ∀ {X : Site} (i : I), (X ⟶ U i) → F.obj (op X)
  natural : ∀ {X Y : Site} (i : I) (f : X ⟶ U i) (g : Y ⟶ X),
    F.map g.op (point i f) = point i (g ≫ f)
  injective : ∀ {X : Site} (i : I), Function.Injective (point (X:=X) i)
  key : ∀ i : I, I → (U i).unop
  overlap : ∀ {X : Site} (i j : I) (f : X ⟶ U i), IsUnit (f.unop.hom (key i j)) ↔
    ∃ g : X ⟶ U j, point i f = point j g

namespace Atlas
variable (P : Atlas F) (i j : P.I)

abbrev V := op (CommAlgCat.of ℂ (Localization.Away (P.key i j)))

def left : P.V i j ⟶ P.U i :=
  (CommAlgCat.ofHom (Algebra.algHom ℂ (P.U i).unop (Localization.Away (P.key i j)))).op

instance mono_left : Mono (P.left i j) where
  right_cancellation := by
    intro Y a b e
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply IsLocalization.algHom_ext (Submonoid.powers (P.key i j))
    exact congrArg (fun f : Y ⟶ P.U i => f.unop.hom) e

theorem unit : IsUnit ((P.left i j).unop.hom (P.key i j)) :=
  IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (P.key i j)) _

def right : P.V i j ⟶ P.U j :=
  ((P.overlap i j (P.left i j)).mp (P.unit i j)).choose

theorem agree : P.point i (P.left i j) = P.point j (P.right i j) :=
  ((P.overlap i j (P.left i j)).mp (P.unit i j)).choose_spec

theorem agree_after (u : X ⟶ P.V i j) :
    P.point i (u ≫ P.left i j) = P.point j (u ≫ P.right i j) := by
  rw [← P.natural,← P.natural,P.agree]

variable (a : X ⟶ P.U i) (b : X ⟶ P.U j) (e : P.point i a = P.point j b)

def together : X ⟶ P.V i j :=
  (CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (P.key i j)
    ((P.overlap i j a).mpr ⟨b,e⟩))).op

@[reassoc]
theorem together_left : P.together i j a b e ≫ P.left i j = a := by
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact IsLocalization.Away.lift_eq (S:=Localization.Away (P.key i j))
    (P.key i j) (g:=a.unop.hom.toRingHom) ((P.overlap i j a).mpr ⟨b,e⟩) x

@[reassoc]
theorem together_right : P.together i j a b e ≫ P.right i j = b := by
  apply P.injective
  rw [← P.agree_after,P.together_left,e]

instance left_id : IsIso (P.left i i) := by
  let f := P.together i i (𝟙 _) (𝟙 _) rfl
  have h : f ≫ P.left i i = 𝟙 _ := P.together_left i i _ _ rfl
  exact ⟨f,(cancel_mono (P.left i i)).mp (by rw [Category.assoc,h,Category.comp_id,Category.id_comp]),h⟩

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
