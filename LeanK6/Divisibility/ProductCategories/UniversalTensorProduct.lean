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
public import LeanK6.Divisibility.ProductCategories.RepUniversal
public import LeanK6.Divisibility.ProductCategories.RepUniversalExact
public import LeanK6.Divisibility.ProductCategories.RepUniversalSimples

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
open CategoryTheory.Prod

abbrev Rex (k : Type) [Field k] (C D : Type 1)
    [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :=
  ObjectProperty.FullSubcategory (C := C ⥤ D)
    (fun F => (F.Additive ∧ F.Linear k) ∧ PreservesFiniteColimits F)

abbrev Birex (k : Type) [Field k] (C D : Type 1)
    [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :=
  ObjectProperty.FullSubcategory (C := C × C ⥤ D)
    (fun F => Bilinear k F ∧ ∀ X, PreservesFiniteColimits (sectL C X ⋙ F) ∧
      PreservesFiniteColimits (sectR X C ⋙ F))

def changeProperty {T : Type*} [Category* T] {P Q : ObjectProperty T} (h : ∀ X, P X ↔ Q X) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := ObjectProperty.ιOfLE (fun X => (h X).mp)
  inverse := ObjectProperty.ιOfLE (fun X => (h X).mpr)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable [HasFiniteBiproducts C] [Linear k D]

def omitExact : Rex k C D ≌ LinearFun k C D :=
  changeProperty (fun F => ⟨And.left, fun h => by
    have := h.1
    exact ⟨h, rightExact A F⟩⟩)

def addExact : BilinearFun k C D ≌ Birex k C D :=
  changeProperty (fun F => ⟨fun h => ⟨h, fun X => by
    have := h.addLeft X
    have := h.addRight X
    exact ⟨rightExact A _, rightExact A _⟩⟩, And.left⟩)

include A in
theorem tensorRightExact (X : C) : PreservesFiniteColimits (sectL C X ⋙ tensor k C) ∧
    PreservesFiniteColimits (sectR X C ⋙ tensor k C) := by
  have := (tensorBilinear k).addLeft X
  have := (tensorBilinear k).addRight X
  exact ⟨rightExact A _, rightExact A _⟩

variable [HasFiniteBiproducts D]

def deligne : Rex k (Mat_ (Pair k C)) D ≌ Birex k C D :=
  (omitExact (productSimples A)).trans ((universal k).trans (addExact A))

theorem deligne_obj (F : Rex k (Mat_ (Pair k C)) D) :
    ((deligne A).functor.obj F).obj = tensor k C ⋙ F.obj := rfl

instance deligneAdditive : (deligne A (D := D)).functor.Additive where
  map_add := rfl

instance deligneLinear : (deligne A (D := D)).functor.Linear k where
  map_smul _ _ := rfl

end LeanK6.Divisibility.ProductCenter.Universal
end
