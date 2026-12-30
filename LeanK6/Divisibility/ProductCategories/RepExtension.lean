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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalModels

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
variable {k : Type} [Field k] {A B C D : Type 1}
  [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D]
  [Preadditive B] [Preadditive C] [Preadditive D] [Linear k B] [Linear k C] [Linear k D]
  [HasFiniteBiproducts C] {S : Type} [Fintype S]

omit [Linear k B] [Linear k D] in
theorem rightExactVia (s : Simples k C S) (e : C ≌ B) [e.functor.Additive]
    (F : B ⥤ D) [F.Additive] : PreservesFiniteColimits F := by
  have := rightExact s (e.functor ⋙ F)
  have := comp_preservesFiniteColimits e.inverse (e.functor ⋙ F)
  have t : e.inverse ⋙ e.functor ⋙ F ≅ F :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso t

def pairRestriction (k : Type) [Field k] [Linear k B] [Linear k D] (u : A ⥤ B) :
    Rex k B D ⥤ (A ⥤ D) where
  obj F := u ⋙ F.obj
  map a := Functor.whiskerLeft u a.hom

variable (u : A ⥤ B) (ff : (pairRestriction (D := D) k u).FullyFaithful)
  (F G : B ⥤ D) [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
  (hf : PreservesFiniteColimits F) (hg : PreservesFiniteColimits G)
  (a : u ⋙ F ≅ u ⋙ G)

def extendAlongTensor : F ≅ G :=
  let P : Rex k B D := ⟨F,⟨inferInstance,inferInstance⟩,hf⟩
  let Q : Rex k B D := ⟨G,⟨inferInstance,inferInstance⟩,hg⟩
  (ObjectProperty.ι _).mapIso (ff.preimageIso (X := P) (Y := Q) a)

theorem extendAlongTensor_app (X : A) :
    (extendAlongTensor u ff F G hf hg a).hom.app (u.obj X) = a.hom.app X := by
  let P : Rex k B D := ⟨F,⟨inferInstance,inferInstance⟩,hf⟩
  let Q : Rex k B D := ⟨G,⟨inferInstance,inferInstance⟩,hg⟩
  exact NatTrans.congr_app (ff.map_preimage (X := P) (Y := Q) a.hom) X

theorem extendAlongTensor_unique (b : F ≅ G)
    (h : ∀ X, b.hom.app (u.obj X) = a.hom.app X) :
    b = extendAlongTensor u ff F G hf hg a := by
  let P : Rex k B D := ⟨F,⟨inferInstance,inferInstance⟩,hf⟩
  let Q : Rex k B D := ⟨G,⟨inferInstance,inferInstance⟩,hg⟩
  let r : P ⟶ Q := ObjectProperty.homMk b.hom
  have e : (pairRestriction k u).map r = a.hom := NatTrans.ext (funext h)
  have eq : r = ff.preimage (X := P) (Y := Q) a.hom :=
    ff.map_injective (e.trans (ff.map_preimage (X := P) (Y := Q) a.hom).symm)
  exact Iso.ext (congrArg (fun x : P ⟶ Q => x.hom) eq)

end

section
variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "O" => ordinary b hb be hbe
local notation "J" => pairing K 𝒞 ⋙ O
local notation "e₀" => ordinaryEquivalence b hb be hbe

variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasFiniteBiproducts D] [Linear K D]

def ordinaryFull : (pairRestriction (D := D) K (J)).FullyFaithful := by
  let E' := ordinaryDeligneReversed b hb be hbe (D := D)
  exact Functor.FullyFaithful.ofFullyFaithful (E'.functor ⋙ ObjectProperty.ι _)

variable (F G : RepCat K E ⥤ D) [F.Additive] [F.Linear K] [G.Additive] [G.Linear K]
  (a : (pairing K (RepCat K H) ⋙ ordinary b hb be hbe) ⋙ F ≅
    (pairing K (RepCat K H) ⋙ ordinary b hb be hbe) ⋙ G)

include b hb be hbe in
omit [HasFiniteBiproducts D] [Linear K D] [F.Linear K] in
theorem ordinaryRex : PreservesFiniteColimits F := by
  let := repSums K E
  let := repSums K H
  have : (e₀).functor.Additive := inferInstanceAs (Mat_.lift O).Additive
  exact rightExactVia (productSimples (RepBlocks.simples b hb)) (e₀) F

def ordinaryExtension : F ≅ G :=
  extendAlongTensor (J) (ordinaryFull b hb be hbe) F G
    (ordinaryRex b hb be hbe F) (ordinaryRex b hb be hbe G) a

theorem ordinaryExtension_app (X : 𝒞 × 𝒞ᴹᵒᵖ) :
    (ordinaryExtension b hb be hbe F G a).hom.app ((J).obj X) = a.hom.app X :=
  extendAlongTensor_app (J) (ordinaryFull b hb be hbe) F G _ _ a X

theorem ordinaryExtension_unique (z : F ≅ G)
    (h : ∀ X, z.hom.app ((J).obj X) = a.hom.app X) :
    z = ordinaryExtension b hb be hbe F G a :=
  extendAlongTensor_unique (J) (ordinaryFull b hb be hbe) F G _ _ a z h

end

end LeanK6.Divisibility.ProductCenter
end
