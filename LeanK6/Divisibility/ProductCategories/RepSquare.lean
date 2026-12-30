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
public import LeanK6.Divisibility.ProductCategories.RepExtension

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped Kronecker

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Universal MonoidalOpposite

section
variable {k : Type} [Field k] {A B C D T : Type 1}
  [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D] [Category.{0} T]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
  [Linear k A] [Linear k B] [Linear k C] [Linear k D]
  [HasFiniteBiproducts A] [HasFiniteBiproducts B] [HasFiniteBiproducts D]
  {S : Type} [Fintype S] (s : Simples k A S)

def extendSquare (u : T ⥤ Pair k A) (F : Pair k A ⥤ B)
    (ff : (pairRestriction (D := D) k (u ⋙ F)).FullyFaithful)
    (M : Mat_ (Pair k A) ≌ B) [M.functor.Additive] [M.functor.Linear k]
    (i : Mat_.embedding (Pair k A) ⋙ M.functor ≅ F)
    (G : B ⥤ D) (X : Pair k A ⥤ C) (Y : C ⥤ D)
    [G.Additive] [X.Additive] [Y.Additive] [G.Linear k] [X.Linear k] [Y.Linear k]
    (a : F ⋙ G ≅ X ⋙ Y) : M.functor ⋙ G ≅ X.mapMat_ ⋙ Mat_.lift Y := by
  have : X.mapMat_.Linear k := {
    map_smul := by
      intro P Q f r
      apply Mat_.hom_ext
      intro i j
      exact X.map_smul r (f i j) }
  have : X.mapMat_.Additive := {
    map_add := by
      intro P Q f g
      apply Mat_.hom_ext
      intro i j
      exact X.map_add (f := f i j) (g := g i j) }
  have : (M.functor ⋙ M.inverse).Linear k := Functor.linear_of_iso k M.unitIso
  have : M.inverse.Linear k := Functor.linear_of_full_essSurj_comp M.functor M.inverse
  let W := X.mapMat_ ⋙ Mat_.lift Y
  let R := M.inverse ⋙ W
  let L := Mat_.embedding (Pair k A)
  have h : L ⋙ X.mapMat_ ≅ X ⋙ Mat_.embedding C := Iso.refl _
  let v : M.functor ⋙ R ≅ W :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight M.unitIso.symm _ ≪≫
      Functor.leftUnitor _
  let j : F ⋙ R ≅ X ⋙ Y :=
    Functor.isoWhiskerRight i.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft L v ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight h _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft X (Mat_.embeddingLiftIso Y)
  let x : (u ⋙ F) ⋙ G ≅ (u ⋙ F) ⋙ R :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft u (a ≪≫ j.symm) ≪≫
      (Functor.associator _ _ _).symm
  let y : G ≅ R := extendAlongTensor _ ff G R (rightExactVia (productSimples s) M G)
    (rightExactVia (productSimples s) M R) x
  exact Functor.isoWhiskerLeft M.functor y ≪≫ v

end

open LeanK6.Ultra

variable {p : ℕ} [Fact p.Prime] {H E : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝓔" => RepCat K E

local notation "𝒦" => Center (RepCat K H)
local notation "M" => centerEquivalence b hb hs be hbe he hse
local notation "G" => pairs b hb hs be hbe he hse

def centerFull :
    (pairRestriction (D := 𝓔) K (pairing K 𝒦 ⋙ G)).FullyFaithful := by
  letI := repSums K E
  let E' := centerDeligneReversed b hb hs be hbe he hse (D := 𝓔)
  exact Functor.FullyFaithful.ofFullyFaithful (E'.functor ⋙ ObjectProperty.ι _)

def productForgetSquare :
    (M).functor ⋙ Center.forget 𝓔 ≅
      (erasePairs K H).mapMat_ ⋙ (ordinaryEquivalence b hb be hbe).functor := by
  letI := repSums K E
  letI := finiteSums be hbe hse
  letI := finiteSums b hb hs
  have : (M).functor.Additive := inferInstanceAs (Mat_.lift G).Additive
  have : (M).functor.Linear K := inferInstanceAs ((Mat_.lift G).Linear K)
  exact extendSquare (centerSimples b hb hs).2 (pairing K 𝒦) (G)
    (centerFull b hb hs be hbe he hse) (M) (Mat_.embeddingLiftIso G) (Center.forget 𝓔)
    (erasePairs K H) (ordinary b hb be hbe) (forgetSquare b hb hs be hbe he hse)

end LeanK6.Divisibility.ProductCenter
end
