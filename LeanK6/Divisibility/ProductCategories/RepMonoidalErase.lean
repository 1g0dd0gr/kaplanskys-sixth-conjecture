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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCoherence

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

theorem erase_map {X Y : P} (f : X ⟶ Y) :
    ((G).map f).f = (O).map ((U).map f) := by
  have h := (forgetSquare b hb hs be hbe he hse).hom.naturality f
  exact (Category.comp_id ((G).map f).f).symm.trans
    (h.trans (Category.id_comp ((O).map ((U).map f))))

theorem erase_tensorator (X Y : P) :
    ((C₀).μ X Y).hom.f = ((P₀).μ ((U).obj X) ((U).obj Y)).hom :=
  RepCat.hom_ext (mat_tensorator b hb hs be hbe he hse X Y)

theorem erase_tensorator_inv (X Y : P) :
    ((C₀).μ X Y).inv.f = ((P₀).μ ((U).obj X) ((U).obj Y)).inv :=
  RepCat.hom_ext (mat_tensorator_inv b hb hs be hbe he hse X Y)

theorem erase_unitor : (C₀).ε.hom.f = (P₀).ε.hom :=
  RepCat.hom_ext (mat_unitor b hb hs be hbe he hse)

theorem erase_unitor_inv : (C₀).ε.inv.f = (P₀).ε.inv := by
  have eq : (Center.forget 𝓔).mapIso (C₀).ε = (P₀).ε :=
    Iso.ext (erase_unitor b hb hs be hbe he hse)
  exact congrArg Iso.inv eq

private theorem comp_equal {B : Type 1} [Category.{0} B] {X Y Z : B}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (e : f = f') (d : g = g') :
    f ≫ g = f' ≫ g' := by rw [e, d]

private theorem tensor_equal {B : Type 1} [Category.{0} B] [MonoidalCategory B] {X Y Z W : B}
    {f f' : X ⟶ Y} {g g' : Z ⟶ W} (e : f = f') (d : g = g') :
    f ⊗ₘ g = f' ⊗ₘ g' := by rw [e, d]

private theorem forget_equal {B : Type 1} [Category.{0} B] [MonoidalCategory B] {X Y : Center B}
    {f g : X ⟶ Y} (e : f = g) : f.f = g.f := congrArg (fun a => a.f) e

local notation "m" => erase_map b hb hs be hbe he hse
local notation "u" => erase_tensorator b hb hs be hbe he hse
local notation "v" => erase_tensorator_inv b hb hs be hbe he hse
local notation "w" => erase_unitor_inv b hb hs be hbe he hse

theorem erase_tensor {X X' Y Y' : P} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    (U).map (f ⊗ₘ g) = (U).map f ⊗ₘ (U).map g := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply (O).map_injective
  refine (m (f ⊗ₘ g)).symm.trans ((forget_equal ((C₀).tensor_map f g)).trans
    (Eq.trans ?_ ((P₀).tensor_map ((U).map f) ((U).map g)).symm))
  exact comp_equal (v X Y) (comp_equal (tensor_equal (m f) (m g)) (u X' Y'))

theorem erase_associator (X Y Z : P) :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    (U).map (α_ X Y Z).hom = (α_ ((U).obj X) ((U).obj Y) ((U).obj Z)).hom := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply (O).map_injective
  refine (m (α_ X Y Z).hom).symm.trans
    ((forget_equal ((C₀).inductionData.associator_eq X Y Z)).trans (Eq.trans ?_
      ((P₀).inductionData.associator_eq ((U).obj X) ((U).obj Y) ((U).obj Z)).symm))
  exact comp_equal (comp_equal (v (X.reversed Y) Z)
    (tensor_equal (v X Y) (rfl : 𝟙 ((G).obj Z).1 = _)))
    (comp_equal (rfl : (α_ ((G).obj X).1 ((G).obj Y).1 ((G).obj Z).1).hom = _)
      (comp_equal (tensor_equal (rfl : 𝟙 ((G).obj X).1 = _) (u Y Z)) (u X (Y.reversed Z))))

theorem erase_left (X : P) :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    (U).map (λ_ X).hom = (λ_ ((U).obj X)).hom := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply (O).map_injective
  refine (m (λ_ X).hom).symm.trans
    ((forget_equal ((C₀).inductionData.leftUnitor_eq X)).trans
      (Eq.trans ?_ ((P₀).inductionData.leftUnitor_eq ((U).obj X)).symm))
  exact comp_equal (comp_equal (v Pair.one X)
    (tensor_equal w (rfl : 𝟙 ((G).obj X).1 = _)))
    (rfl : (λ_ ((G).obj X).1).hom = _)

theorem erase_right (X : P) :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    (U).map (ρ_ X).hom = (ρ_ ((U).obj X)).hom := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply (O).map_injective
  refine (m (ρ_ X).hom).symm.trans
    ((forget_equal ((C₀).inductionData.rightUnitor_eq X)).trans
      (Eq.trans ?_ ((P₀).inductionData.rightUnitor_eq ((U).obj X)).symm))
  exact comp_equal (comp_equal (v X Pair.one)
    (tensor_equal (rfl : 𝟙 ((G).obj X).1 = _) w))
    (rfl : (ρ_ ((G).obj X).1).hom = _)

end LeanK6.Divisibility.ProductCenter
end
