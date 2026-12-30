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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalErase
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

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

variable {p : ℕ} [Fact p.Prime] {H E ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι (Local p) H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝒞" => RepCat K H
local notation "𝒦" => Center (RepCat K H)
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "P" => Pair K 𝒦
local notation "G" => pairs b hb hs be hbe he hse
local notation "O" => ordinary b hb be hbe
local notation "P₀" => plain b hb be hbe he
local notation "C₀" => centered b hb hs be hbe he hse
local notation "U" => erasePairs K H

@[instance_reducible]
def eraseMonoidal :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    (U).Monoidal := by
  letI := (C₀).structureOn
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
    have h := erase_tensor b hb hs be hbe he hse f (𝟙 Z)
    rw [tensorHom_id, (U).map_id, tensorHom_id] at h
    exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
  · intro X Y Z f
    have h := erase_tensor b hb hs be hbe he hse (𝟙 Z) f
    rw [id_tensorHom, (U).map_id, id_tensorHom] at h
    exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
  · intro X Y Z
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact erase_associator b hb hs be hbe he hse X Y Z
  · intro X
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact (erase_left b hb hs be hbe he hse X).symm
  · intro X
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    exact (erase_right b hb hs be hbe he hse X).symm

theorem forgetSquare_monoidal :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    letI := (C₀).monoidal
    letI := (P₀).monoidal
    letI := eraseMonoidal b hb hs be hbe he hse
    NatTrans.IsMonoidal (forgetSquare b hb hs be hbe he hse).hom := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  let := (C₀).monoidal
  let := (P₀).monoidal
  let := eraseMonoidal b hb hs be hbe he hse
  constructor
  · change (𝟙 _ ≫ (C₀).ε.hom.f) ≫ 𝟙 _ = (P₀).ε.hom ≫ (O).map (𝟙 _)
    rw [Category.id_comp, Category.comp_id, (O).map_id, Category.comp_id]
    exact erase_unitor b hb hs be hbe he hse
  · intro X Y
    change (𝟙 _ ≫ ((C₀).μ X Y).hom.f) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ ((P₀).μ ((U).obj X) ((U).obj Y)).hom ≫ (O).map (𝟙 _)
    rw [Category.id_comp, Category.comp_id, (O).map_id, Category.comp_id,
      id_tensorHom_id, Category.id_comp]
    exact erase_tensorator b hb hs be hbe he hse X Y

end LeanK6.Divisibility.ProductCenter
end
