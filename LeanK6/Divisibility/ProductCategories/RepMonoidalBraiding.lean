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
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import LeanK6.Divisibility.ProductCategories.RepMonoidalStrict

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanK6.Ultra
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MonoidalOpposite BraidedCategory CategoryTheory.Prod

@[instance_reducible]
def factorBraiding (A B : Type 1) [Category.{0} A] [Category.{0} B] [MonoidalCategory A]
    [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B] : BraidedCategory (A × B) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_left {_ _} f Z := CategoryTheory.Prod.hom_ext
    (braiding_naturality_left f.1 Z.1) (braiding_naturality_left f.2 Z.2)
  braiding_naturality_right X {_ _} f := CategoryTheory.Prod.hom_ext
    (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  hexagon_forward X Y Z := CategoryTheory.Prod.hom_ext
    (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z := CategoryTheory.Prod.hom_ext
    (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)

@[instance_reducible]
def productBraiding (C : Type 1) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (C × Cᴹᵒᵖ) := by
  letI := reverseBraiding Cᴹᵒᵖ
  exact factorBraiding C Cᴹᵒᵖ

theorem productBraiding_eq {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C × Cᴹᵒᵖ) :
    letI := productBraiding C
    (β_ X Y).hom = (β_ X.1 Y.1).hom ×ₘ (β_ X.2.unmop Y.2.unmop).inv.mop := rfl

namespace Pairing

variable {k : Type} [Field k] {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {F : Pair k C ⥤ D} [F.Full] [F.Faithful]
  (u : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X.reversed Y)) (e : 𝟙_ D ≅ F.obj Pair.one)

local notation "P" => Pair k C
local notation "W" => pairing k C
local notation "q" => reversed u e

@[instance_reducible]
def braided (m : letI := (q).structureOn; (W).Monoidal)
    (hμ : ∀ X Y, letI := (q).structureOn
      letI := m
      Functor.LaxMonoidal.μ (W) X Y = 𝟙 _)
    (hβ : ∀ X Y : P, letI := (q).structureOn
      letI := (q).braided
      (β_ X Y).hom = Pair.pure (X.reversed Y) (Y.reversed X)
        (β_ X.left Y.left).hom (β_ X.right Y.right).inv) :
    letI := productBraiding C
    letI := (q).structureOn
    letI := (q).braided
    (W).Braided := by
  letI := productBraiding C
  letI := (q).structureOn
  letI := (q).braided
  letI := m
  refine { braided := ?_ }
  intro X Y
  rw [hμ, hμ, Category.id_comp, Category.comp_id]
  exact (hβ ((W).obj X) ((W).obj Y)).symm

end Pairing
end LeanK6.Divisibility.ProductCenter
end
