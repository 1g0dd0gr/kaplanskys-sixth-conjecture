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
public import LeanK6.Divisibility.ProductCategories.RepUniversalTransport
public import LeanK6.Divisibility.ProductCategories.RepMonoidalPairing

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

open CategoryTheory.Prod Copposite MonoidalOpposite
variable {k : Type} [Field k] [Linear k C] [Linear k D]
  {A B : Type 1} [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B]

def IsRex (k : Type) [Field k] {A D : Type 1} [Category.{0} A] [Category.{0} D]
    [Preadditive A] [Preadditive D] [Linear k A] [Linear k D] (F : A ⥤ D) : Prop :=
  (F.Additive ∧ F.Linear k) ∧ PreservesFiniteColimits F

def IsBirex (k : Type) [Field k] {C B D : Type 1} [Category.{0} C] [Category.{0} B]
    [Category.{0} D] [Preadditive C] [Preadditive B] [Preadditive D]
    [Linear k C] [Linear k B] [Linear k D] (F : C × B ⥤ D) : Prop :=
  (∀ Y, IsRex k (sectL C Y ⋙ F)) ∧ (∀ X, IsRex k (sectR X B ⋙ F))

abbrev MixedBirex (k : Type) [Field k] (C B D : Type 1) [Category.{0} C] [Category.{0} B]
    [Category.{0} D] [Preadditive C] [Preadditive B] [Preadditive D]
    [Linear k C] [Linear k B] [Linear k D] :=
  ObjectProperty.FullSubcategory (C := C × B ⥤ D) (IsBirex k)

def sameFactors : Birex k C D ≌ MixedBirex k C C D :=
  changeProperty (by
    intro F
    constructor
    · rintro ⟨h, e⟩
      exact ⟨fun Y => ⟨⟨h.addLeft Y, h.linearLeft Y⟩, (e Y).1⟩,
        fun X => ⟨⟨h.addRight X, h.linearRight X⟩, (e X).2⟩⟩
    · rintro ⟨l, r⟩
      exact ⟨⟨fun Y => (l Y).1.1, fun Y => (l Y).1.2,
        fun X => (r X).1.1, fun X => (r X).1.2⟩, fun X => ⟨(l X).2, (r X).2⟩⟩)

theorem IsBirex.precomp {F : C × B ⥤ D} (h : IsBirex k F)
    (T : A ⥤ B) [T.Additive] [T.Linear k] [PreservesFiniteColimits T] :
    IsBirex k ((𝟭 C).prod T ⋙ F) := by
  constructor
  · intro Y
    have e : sectL C Y ⋙ (𝟭 C).prod T ⋙ F = sectL C (T.obj Y) ⋙ F := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro X X' f
      simp
    rw [e]
    exact h.1 _
  · intro X
    obtain ⟨⟨ha, hl⟩, hr⟩ := h.2 X
    change IsRex k (T ⋙ sectR X B ⋙ F)
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

def secondFactor (e : A ≌ B) [e.functor.Additive] [e.functor.Linear k] :
    MixedBirex k C B D ≌ MixedBirex k C A D := by
  have h : (e.functor ⋙ e.inverse).Linear k := Functor.linear_of_iso k e.unitIso
  have hi : e.inverse.Linear k := Functor.linear_of_full_essSurj_comp e.functor e.inverse
  exact fullRestriction ((CategoryTheory.Equivalence.refl : C ≌ C).prod e).symm.congrLeft
    (fun _ h => IsBirex.precomp h e.functor) (fun _ h => IsBirex.precomp h e.inverse)

def reverseFactor : Birex k C D ≌ MixedBirex k C Cᴹᵒᵖ D := by
  have ha : (unmopEquiv C).functor.Additive := ⟨rfl⟩
  have hl : (unmopEquiv C).functor.Linear k := ⟨fun _ _ => rfl⟩
  exact sameFactors.trans (secondFactor (unmopEquiv C))

open LeanK6.Statements.Fusion
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D] {S : Type} [Fintype S] (s : Simples k C S)

def deligneReversed : Rex k (Mat_ (Pair k C)) D ≌ MixedBirex k C Cᴹᵒᵖ D :=
  (deligne s).trans reverseFactor

theorem deligneReversed_obj (F : Rex k (Mat_ (Pair k C)) D) :
    ((deligneReversed s).functor.obj F).obj =
      (pairing k C ⋙ Mat_.embedding (Pair k C)) ⋙ F.obj := rfl

theorem deligneReversed_map {F G : Rex k (Mat_ (Pair k C)) D} (a : F ⟶ G) (X : C × Cᴹᵒᵖ) :
    ((deligneReversed s).functor.map a).hom.app X =
      a.hom.app ((pairing k C ⋙ Mat_.embedding (Pair k C)).obj X) := rfl

instance : (deligneReversed s (D := D)).functor.Additive where
  map_add := rfl

instance : (deligneReversed s (D := D)).functor.Linear k where
  map_smul _ _ := rfl

end LeanK6.Divisibility.ProductCenter.Universal
end
