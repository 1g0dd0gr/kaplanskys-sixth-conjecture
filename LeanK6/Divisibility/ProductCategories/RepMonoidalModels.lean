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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalRex
public import LeanK6.Divisibility.ProductCategories.RepUniversalModels
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCenterPairing
public import LeanK6.Divisibility.ProductCategories.RepMonoidalComparison
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCopStructure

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

open Universal Copposite MonoidalOpposite

variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasFiniteBiproducts D]

section Ordinary
variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  [Linear K D]

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "O" => ordinary b hb be hbe
local notation "Q" => Copposite.equiv b hb hs
local notation "𝓓" => Copposite.Reps b hb hs
local notation "G" => Copposite.external b hb hs be hbe

def ordinaryDeligneReversed : Rex K 𝓔 D ≌ MixedBirex K 𝒞 𝒞ᴹᵒᵖ D :=
  (ordinaryDeligne b hb be hbe).trans reverseFactor

theorem ordinaryDeligneReversed_obj (F : Rex K 𝓔 D) :
    ((ordinaryDeligneReversed b hb be hbe).functor.obj F).obj = (pairing K 𝒞 ⋙ O) ⋙ F.obj := rfl

theorem ordinaryDeligneReversed_map {F F' : Rex K 𝓔 D} (a : F ⟶ F') (X : 𝒞 × 𝒞ᴹᵒᵖ) :
    ((ordinaryDeligneReversed b hb be hbe).functor.map a).hom.app X =
      a.hom.app ((pairing K 𝒞 ⋙ O).obj X) := rfl

instance : (ordinaryDeligneReversed b hb be hbe (D := D)).functor.Additive where
  map_add := rfl

instance : (ordinaryDeligneReversed b hb be hbe (D := D)).functor.Linear K where
  map_smul _ _ := rfl

def ordinaryDeligneCop : Rex K 𝓔 D ≌ MixedBirex K 𝒞 𝓓 D := by
  have ha : (Q).symm.functor.Additive := inferInstanceAs (Q).inverse.Additive
  have hl : (Q).symm.functor.Linear K := inferInstanceAs ((Q).inverse.Linear K)
  exact (ordinaryDeligneReversed b hb be hbe).trans (secondFactor (Q).symm)

theorem ordinaryDeligneCop_obj (F : Rex K 𝓔 D) :
    ((ordinaryDeligneCop b hb hs be hbe).functor.obj F).obj = G ⋙ F.obj := rfl

theorem ordinaryDeligneCop_map {F F' : Rex K 𝓔 D} (a : F ⟶ F') (X : 𝒞 × 𝓓) :
    ((ordinaryDeligneCop b hb hs be hbe).functor.map a).hom.app X = a.hom.app ((G).obj X) := rfl

instance : (ordinaryDeligneCop b hb hs be hbe (D := D)).functor.Additive where
  map_add := rfl

instance : (ordinaryDeligneCop b hb hs be hbe (D := D)).functor.Linear K where
  map_smul _ _ := rfl

end Ordinary

section Central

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

variable [Linear (Local p) D]

def centerDeligneReversed : Rex K (Center 𝓔) D ≌ MixedBirex K 𝒦 𝒦ᴹᵒᵖ D :=
  (centerDeligne b hb hs be hbe he hse).trans reverseFactor

theorem centerDeligneReversed_obj (F : Rex K (Center 𝓔) D) :
    ((centerDeligneReversed b hb hs be hbe he hse).functor.obj F).obj =
      (pairing K 𝒦 ⋙ G) ⋙ F.obj := rfl

theorem centerDeligneReversed_map {F F' : Rex K (Center 𝓔) D} (a : F ⟶ F') (X : 𝒦 × 𝒦ᴹᵒᵖ) :
    ((centerDeligneReversed b hb hs be hbe he hse).functor.map a).hom.app X =
      a.hom.app ((pairing K 𝒦 ⋙ G).obj X) := rfl

instance : (centerDeligneReversed b hb hs be hbe he hse (D := D)).functor.Additive where
  map_add := rfl

instance : (centerDeligneReversed b hb hs be hbe he hse (D := D)).functor.Linear K where
  map_smul _ _ := rfl

end Central

end LeanK6.Divisibility.ProductCenter
end
