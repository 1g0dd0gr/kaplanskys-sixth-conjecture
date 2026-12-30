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
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import LeanK6.Divisibility.ProductCategories.Core

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.MonoidalCategory

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory D]

structure Constraints (F : C ⥤ D) where
  tensor : C → C → C
  unit : C
  μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (tensor X Y)
  ε : 𝟙_ D ≅ F.obj unit

namespace Constraints
variable {F : C ⥤ D} [F.Full] [F.Faithful] (q : Constraints F)

@[instance_reducible]
def ops : MonoidalCategoryStruct C where
  tensorObj := q.tensor
  tensorUnit := q.unit
  whiskerLeft X _ _ f := F.preimage ((q.μ _ _).inv ≫ (F.obj X ◁ F.map f) ≫ (q.μ _ _).hom)
  whiskerRight f Y := F.preimage ((q.μ _ _).inv ≫ (F.map f ▷ F.obj Y) ≫ (q.μ _ _).hom)
  tensorHom f g := F.preimage ((q.μ _ _).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (q.μ _ _).hom)
  associator X Y Z := F.preimageIso
    (((q.μ _ _).symm ≪≫ ((q.μ _ _).symm ⊗ᵢ .refl _))
      ≪≫ α_ (F.obj X) (F.obj Y) (F.obj Z)
      ≪≫ ((.refl _ ⊗ᵢ q.μ _ _) ≪≫ q.μ _ _))
  leftUnitor X := F.preimageIso
    (((q.μ _ _).symm ≪≫ (q.ε.symm ⊗ᵢ .refl _)) ≪≫ λ_ (F.obj X))
  rightUnitor X := F.preimageIso
    (((q.μ _ _).symm ≪≫ (.refl _ ⊗ᵢ q.ε.symm)) ≪≫ ρ_ (F.obj X))

def inductionData : letI := q.ops; Monoidal.InducingFunctorData F :=
  letI := q.ops
  { μIso := q.μ
    εIso := q.ε
    whiskerLeft_eq := fun _ {_ _} _ => F.map_preimage _
    whiskerRight_eq := fun {_ _} _ _ => F.map_preimage _
    tensorHom_eq := fun {_ _ _ _} _ _ => F.map_preimage _
    associator_eq := fun _ _ _ => F.map_preimage _
    leftUnitor_eq := fun _ => F.map_preimage _
    rightUnitor_eq := fun _ => F.map_preimage _ }

@[instance_reducible]
def structureOn : MonoidalCategory C :=
  letI := q.ops
  Monoidal.induced F q.inductionData

@[instance_reducible]
def monoidal : letI := q.structureOn; F.Monoidal :=
  letI := q.ops
  Monoidal.fromInducedMonoidal F q.inductionData

theorem tensor_map {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := q.structureOn
    F.map (f ⊗ₘ g) = (q.μ _ _).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (q.μ _ _).hom :=
  F.map_preimage _

variable [BraidedCategory D]

@[instance_reducible]
def braided : letI := q.structureOn; BraidedCategory C :=
  letI := q.structureOn
  letI := q.monoidal
  BraidedCategory.ofFullyFaithful F

theorem braid_map (X Y : C) :
    letI := q.structureOn
    letI := q.braided
    F.map (β_ X Y).hom = (q.μ X Y).inv ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ (q.μ Y X).hom :=
  F.map_preimage _

end Constraints
end LeanK6.Divisibility.ProductCenter
end
