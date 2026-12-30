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
public import LeanK6.Divisibility.ProductCategories.UniversalTensorProduct

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

open LeanK6.Statements.Fusion
variable {k : Type} [Field k] [Linear k C] {S : Type} [Fintype S] (A : Simples k C S)
open CategoryTheory.Prod
variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear k B] [Linear k D]

def fullRestriction {T V : Type*} [Category* T] [Category* V]
    {P : ObjectProperty T} {Q : ObjectProperty V} (e : T ≌ V)
    (h : ∀ X, P X → Q (e.functor.obj X)) (g : ∀ Y, Q Y → P (e.inverse.obj Y)) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := Q.lift (P.ι ⋙ e.functor) (fun X => h X.obj X.property)
  inverse := P.lift (Q.ι ⋙ e.inverse) (fun Y => g Y.obj Y.property)
  unitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (e.unitIso.app X.obj))
    (fun a => ObjectProperty.hom_ext _ (e.unitIso.hom.naturality a.hom))
  counitIso := NatIso.ofComponents (fun Y => ObjectProperty.isoMk _ (e.counitIso.app Y.obj))
    (fun a => ObjectProperty.hom_ext _ (e.counitIso.hom.naturality a.hom))
  functor_unitIso_comp X := ObjectProperty.hom_ext _ (e.functor_unit_comp X.obj)

def rexTransport (k : Type) [Field k] [Linear k B] [Linear k C] [Linear k D]
    (e : C ≌ B) [e.functor.Additive] [e.functor.Linear k] :
    Rex k B D ≌ Rex k C D := by
  have he : (e.functor ⋙ e.inverse).Linear k := Functor.linear_of_iso k e.unitIso
  have hi : e.inverse.Linear k := Functor.linear_of_full_essSurj_comp e.functor e.inverse
  refine fullRestriction (e.symm.congrLeft (E := D)) ?_ ?_
  · intro F h
    obtain ⟨⟨ha, hl⟩, hr⟩ := h
    exact ⟨⟨inferInstanceAs (e.functor ⋙ F).Additive,
      inferInstanceAs ((e.functor ⋙ F).Linear k)⟩, comp_preservesFiniteColimits e.functor F⟩
  · intro F h
    obtain ⟨⟨ha, hl⟩, hr⟩ := h
    exact ⟨⟨inferInstanceAs (e.inverse ⋙ F).Additive,
      inferInstanceAs ((e.inverse ⋙ F).Linear k)⟩, comp_preservesFiniteColimits e.inverse F⟩

variable [HasFiniteBiproducts C] (P : Pair k C ⥤ B) [P.Additive] [P.Linear k]

def externalRestriction : Rex k B D ⥤ Birex k C D where
  obj F := ⟨(purePair k C ⋙ P) ⋙ F.obj, by
    obtain ⟨⟨ha, hl⟩, _⟩ := F.property
    have h := ((pureBilinear k).comp P).comp F.obj
    refine ⟨h, fun X => ?_⟩
    have := h.addLeft X
    have := h.addRight X
    exact ⟨rightExact A _, rightExact A _⟩⟩
  map a := ObjectProperty.homMk (Functor.whiskerLeft (purePair k C ⋙ P) a.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance externalRestrictionAdditive : (externalRestriction A P (D := D)).Additive where
  map_add := rfl

instance externalRestrictionLinear : (externalRestriction A P (D := D)).Linear k where
  map_smul _ _ := rfl

variable [HasFiniteBiproducts B] [HasFiniteBiproducts D] [(Mat_.lift P).IsEquivalence]

local instance : (Mat_.lift P).asEquivalence.functor.Additive :=
  inferInstanceAs (Mat_.lift P).Additive

local instance : (Mat_.lift P).asEquivalence.functor.Linear k :=
  inferInstanceAs ((Mat_.lift P).Linear k)

def compareRestriction :
    ((rexTransport k (Mat_.lift P).asEquivalence).trans (deligne A)).functor ≅
      externalRestriction A P (D := D) := by
  let h : tensor k C ⋙ Mat_.lift P ≅ purePair k C ⋙ P :=
    Functor.associator (purePair k C) _ (Mat_.lift P) ≪≫
      Functor.isoWhiskerLeft _ (Mat_.embeddingLiftIso P)
  refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _
    ((Functor.associator (tensor k C) (Mat_.lift P) F.obj).symm ≪≫
      Functor.isoWhiskerRight h F.obj)) ?_
  intro F G a
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  change a.hom.app _ ≫ (𝟙 _ ≫ G.obj.map (h.hom.app X)) =
    (𝟙 _ ≫ F.obj.map (h.hom.app X)) ≫ a.hom.app _
  rw [Category.id_comp, Category.id_comp]
  exact (a.hom.naturality (h.hom.app X)).symm

def deligneVia : Rex k B D ≌ Birex k C D := by
  have := Functor.isEquivalence_of_iso (compareRestriction A P (D := D))
  exact (externalRestriction A P).asEquivalence

end LeanK6.Divisibility.ProductCenter.Universal
end
