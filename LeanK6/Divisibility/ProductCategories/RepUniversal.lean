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
public import LeanK6.Divisibility.ProductCategories.RepUniversalTensor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

abbrev LinearFun (k : Type) [Field k] (C D : Type 1)
    [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :=
  ObjectProperty.FullSubcategory (C := C ⥤ D) (fun F => F.Additive ∧ F.Linear k)

abbrev BilinearFun (k : Type) [Field k] (C D : Type 1)
    [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :=
  ObjectProperty.FullSubcategory (C := C × C ⥤ D) (Bilinear k)

def tensor (k : Type) [Field k] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] :
    C × C ⥤ Mat_ (Pair k C) :=
  purePair k C ⋙ Mat_.embedding (Pair k C)

variable (k : Type) [Field k] [Linear k C] [Linear k D]

theorem tensorBilinear : Bilinear k (tensor k C) :=
  (pureBilinear k).comp (Mat_.embedding (Pair k C))

local notation "P" => Pair k C
local notation "U" => Mat_.embedding P
local notation "L" => LinearFun k (Mat_ P) D
local notation "B" => BilinearFun k C D

def restriction : L ⥤ B where
  obj F := ⟨tensor k C ⋙ F.obj, by
    let h := F.property.1
    let h' := F.property.2
    exact (tensorBilinear k).comp F.obj⟩
  map a := ObjectProperty.homMk (Functor.whiskerLeft (tensor k C) a.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "R" => restriction k (C := C) (D := D)

instance restrictionAdditive : (R).Additive where
  map_add := rfl

instance restrictionLinear : (R).Linear k where
  map_smul _ _ := rfl

instance restrictionFaithful : (R).Faithful where
  map_injective {F G} a b h := by
    let hf := F.property.1
    apply ObjectProperty.hom_ext
    apply matrixNat_ext
    intro X
    exact congrArg (fun f : (R).obj F ⟶ (R).obj G => f.hom.app (X.left, X.right)) h

instance restrictionFull : (R).Full where
  map_surjective {F G} a := by
    let hf := F.property.1
    let hf' := F.property.2
    let hg := G.property.1
    let hg' := G.property.2
    let α : U ⋙ F.obj ⟶ U ⋙ G.obj := pairNat (F := U ⋙ F.obj) (G := U ⋙ G.obj) a.hom
    refine ⟨ObjectProperty.homMk (matrixNat α), ?_⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    exact matrixNat_app α ((purePair k C).obj X)

variable [HasFiniteBiproducts D]

def extend (F : B) : L :=
  ⟨Mat_.lift F.property.extend, inferInstance, inferInstance⟩

def extensionIso (F : B) : (R).obj (extend k F) ≅ F :=
  ObjectProperty.isoMk _ ((Functor.associator (purePair k C) U _) ≪≫
    Functor.isoWhiskerLeft (purePair k C) (Mat_.embeddingLiftIso F.property.extend) ≪≫
    F.property.restrictIso)

instance restrictionEquivalence : (R).IsEquivalence where
  essSurj := ⟨fun F => ⟨extend k F, ⟨extensionIso k F⟩⟩⟩

def universal : L ≌ B := (R).asEquivalence

end LeanK6.Divisibility.ProductCenter.Universal
end
