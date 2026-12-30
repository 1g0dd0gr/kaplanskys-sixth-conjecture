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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCopLinear
public import LeanK6.Divisibility.ProductCategories.RepUniversalTensor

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

def pairing (K : Type) [Field K] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear K C] :
    C × Cᴹᵒᵖ ⥤ Pair K C :=
  (𝟭 C).prod (unmopFunctor C) ⋙ Universal.purePair K C

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "R" => outer b hb be hbe
local notation "O" => ordinary b hb be hbe
local notation "T" => outerMap b hb be hbe
local notation "P₀" => plain b hb be hbe he
open MonoidalOpposite
local notation "W" => pairing K 𝒞

theorem pairing_tensor {X X' Y Y' : 𝒞 × 𝒞ᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := (P₀).structureOn
    (W).map f ⊗ₘ (W).map g = (W).map (f ⊗ₘ g) :=
  plain_tensor_reversed b hb be hbe he ((W).obj X) ((W).obj X') ((W).obj Y) ((W).obj Y')
    f.1 f.2.unmop g.1 g.2.unmop

@[instance_reducible]
def pairingMonoidal :
    letI := (P₀).structureOn
    (W).Monoidal := by
  letI := (P₀).structureOn
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    have h := pairing_tensor b hb be hbe he f (𝟙 Z)
    rw [tensorHom_id, (W).map_id, tensorHom_id] at h
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  · intro X Y Z f
    have h := pairing_tensor b hb be hbe he (𝟙 Z) f
    rw [id_tensorHom, (W).map_id, id_tensorHom] at h
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  · intro X Y Z
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact (plain_associator_reversed b hb be hbe he ((W).obj X) ((W).obj Y) ((W).obj Z)).symm
  · intro X
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact plain_left_reversed b hb be hbe he ((W).obj X)
  · intro X
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    exact plain_right_reversed b hb be hbe he ((W).obj X)

end LeanK6.Divisibility.ProductCenter
end
