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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalSquare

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

theorem erase_constraints :
    letI := (C₀).structureOn
    letI := (P₀).structureOn
    letI := eraseMonoidal b hb hs be hbe he hse
    Functor.Monoidal.εIso (U) = Iso.refl _ ∧
      ∀ X Y, Functor.Monoidal.μIso (U) X Y = Iso.refl _ :=
  ⟨rfl, fun _ _ => rfl⟩

include b hb hs be hbe he hse in
theorem erase_ext {X Y : P} {f g : X ⟶ Y} (h : (U).map f = (U).map g) : f = g := by
  apply (G).map_injective
  apply CategoryTheory.Center.ext
  exact (erase_map b hb hs be hbe he hse f).trans
    (((O).congr_map h).trans (erase_map b hb hs be hbe he hse g).symm)

theorem associator_reversed (X Y Z : P) :
    letI := (C₀).structureOn
    (α_ X Y Z).hom =
      Pair.pure ((X.reversed Y).reversed Z) (X.reversed (Y.reversed Z))
        (α_ X.left Y.left Z.left).hom (α_ Z.right Y.right X.right).inv := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply erase_ext b hb hs be hbe he hse
  refine (erase_associator b hb hs be hbe he hse X Y Z).trans
    ((plain_associator_reversed b hb be hbe he ((U).obj X) ((U).obj Y) ((U).obj Z)).trans ?_)
  have h := eraseMap_pure K H (X := (X.reversed Y).reversed Z) (Y := X.reversed (Y.reversed Z))
    (α_ X.left Y.left Z.left).hom (α_ Z.right Y.right X.right).inv
  erw [Center.associator_inv_f] at h
  exact h.symm

theorem left_reversed (X : P) :
    letI := (C₀).structureOn
    (λ_ X).hom = Pair.pure (Pair.one.reversed X) X (λ_ X.left).hom (ρ_ X.right).hom := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply erase_ext b hb hs be hbe he hse
  refine (erase_left b hb hs be hbe he hse X).trans
    ((plain_left_reversed b hb be hbe he ((U).obj X)).trans ?_)
  exact (eraseMap_pure K H (X := Pair.one.reversed X) (Y := X)
    (λ_ X.left).hom (ρ_ X.right).hom).symm

theorem right_reversed (X : P) :
    letI := (C₀).structureOn
    (ρ_ X).hom = Pair.pure (X.reversed Pair.one) X (ρ_ X.left).hom (λ_ X.right).hom := by
  let := (C₀).structureOn
  let := (P₀).structureOn
  apply erase_ext b hb hs be hbe he hse
  refine (erase_right b hb hs be hbe he hse X).trans
    ((plain_right_reversed b hb be hbe he ((U).obj X)).trans ?_)
  exact (eraseMap_pure K H (X := X.reversed Pair.one) (Y := X)
    (ρ_ X.left).hom (λ_ X.right).hom).symm

end LeanK6.Divisibility.ProductCenter
end
