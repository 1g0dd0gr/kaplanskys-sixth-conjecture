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

public import LeanK6.LinkInvariants.FramedLinks
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

section Category
variable {a b c d : Ends C}

abbrev Diagram (a b : Ends C) := Quot (@Isotopic C a b)

def depict (f : Tangle C a b) : Diagram a b := Quot.mk _ f

def composite (f : Diagram a b) (g : Diagram b c) : Diagram a c :=
  Quot.lift₂ (fun u v => depict (Tangle.stack u v))
    (fun _ _ _ h => Quot.sound (Isotopic.stack (.refl _) h))
    (fun _ _ _ h => Quot.sound (Isotopic.stack h (.refl _))) f g

scoped instance : Category (Ends C) where
  Hom := Diagram
  id a := depict (.wires a)
  comp := composite
  id_comp := by rintro _ _ ⟨f⟩; exact Quot.sound (.wires_stack f)
  comp_id := by rintro _ _ ⟨f⟩; exact Quot.sound (.stack_wires f)
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quot.sound (.stack_assoc f g h)

def parallel (f : Diagram a b) (g : Diagram c d) : (a.beside c) ⟶ (b.beside d) :=
  Quot.lift₂ (fun u v => depict (Tangle.beside u v))
    (fun _ _ _ h => Quot.sound (Isotopic.beside (.refl _) h))
    (fun _ _ _ h => Quot.sound (Isotopic.beside h (.refl _))) f g

theorem present (f : a ⟶ b) : ∃ u : Tangle C a b, depict u = f := by
  obtain ⟨u⟩ := f
  exact ⟨u,rfl⟩

theorem parallel_id (a b : Ends C) : parallel (𝟙 a) (𝟙 b) = 𝟙 (a.beside b) :=
  Quot.sound (Isotopic.wires_beside a b)

theorem parallel_comp {u v : Ends C} (f : a ⟶ b) (g : c ⟶ d) (h : b ⟶ u) (k : d ⟶ v) :
    parallel f g ≫ parallel h k = parallel (f ≫ h) (g ≫ k) := by
  obtain ⟨f,rfl⟩ := present f
  obtain ⟨g,rfl⟩ := present g
  obtain ⟨h,rfl⟩ := present h
  obtain ⟨k,rfl⟩ := present k
  exact Quot.sound (Isotopic.slide f h g k).symm

scoped instance : MonoidalCategory (Ends C) where
  tensorObj := Ends.beside
  tensorUnit := .empty
  tensorHom := parallel
  whiskerLeft a _ _ f := parallel (𝟙 a) f
  whiskerRight f a := parallel f (𝟙 a)
  associator a b c := ⟨depict (.assoc a b c),depict (.assocInv a b c),
    Quot.sound (Isotopic.assoc_inv a b c),Quot.sound (Isotopic.inv_assoc a b c)⟩
  leftUnitor a := ⟨depict (.left a), depict (.leftInv a),
    Quot.sound (Isotopic.left_inv a),Quot.sound (Isotopic.inv_left a)⟩
  rightUnitor a := ⟨depict (.right a), depict (.rightInv a),
    Quot.sound (Isotopic.right_inv a),Quot.sound (Isotopic.inv_right a)⟩
  tensorHom_def := by
    intro a b c d f g
    exact (by rw [parallel_comp,Category.comp_id,Category.id_comp] :
      parallel f g = parallel f (𝟙 c) ≫ parallel (𝟙 b) g)
  id_tensorHom_id := parallel_id
  tensorHom_comp_tensorHom f g h k := parallel_comp f g h k
  whiskerLeft_id := parallel_id
  id_whiskerRight := parallel_id
  associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quot.sound (Isotopic.assoc_natural f g h)
  leftUnitor_naturality := by rintro _ _ ⟨f⟩; exact Quot.sound (Isotopic.left_natural f)
  rightUnitor_naturality := by rintro _ _ ⟨f⟩; exact Quot.sound (Isotopic.right_natural f)
  pentagon a b c d := by
    rw [← Category.assoc]
    exact Quot.sound (Isotopic.pentagon a b c d).symm
  triangle a b := Quot.sound (Isotopic.triangle a b)

end Category

open MonoidalCategory

def crosses (a b : Ends C) : a ⊗ b ≅ b ⊗ a :=
  ⟨depict (.over a b),depict (.under b a),
    Quot.sound (Isotopic.over_under a b), Quot.sound (Isotopic.under_over b a)⟩

theorem cross_distribute (a b c : Ends C) :
    (crosses a (b ⊗ c)).hom =
      (α_ a b c).inv ≫ (crosses a b).hom ▷ c ≫ (α_ b a c).hom ≫
      b ◁ (crosses a c).hom ≫ (α_ b c a).inv := by
  rw [← Category.assoc,← Category.assoc,← Category.assoc]
  exact Quot.sound (Isotopic.over_right a b c)

theorem distribute_cross (a b c : Ends C) :
    (crosses (a ⊗ b) c).hom =
      (α_ a b c).hom ≫ a ◁ (crosses b c).hom ≫ (α_ a c b).inv ≫
      (crosses a c).hom ▷ b ≫ (α_ c a b).hom := by
  rw [← Category.assoc,← Category.assoc,← Category.assoc]
  exact Quot.sound (Isotopic.over_left a b c)

scoped instance : BraidedCategory (Ends C) where
  braiding := crosses
  braiding_naturality_right := by
    rintro a _ _ ⟨f⟩
    exact Quot.sound (Isotopic.over_natural (.wires a) f)
  braiding_naturality_left := by
    rintro _ _ ⟨f⟩ a
    exact Quot.sound (Isotopic.over_natural f (.wires a))
  hexagon_forward := by
    intro a b c
    rw [cross_distribute]
    simp only [Category.assoc,Iso.inv_hom_id,Iso.hom_inv_id_assoc,Category.comp_id]
  hexagon_reverse := by
    intro a b c
    rw [distribute_cross]
    simp only [Category.assoc,Iso.hom_inv_id,Iso.inv_hom_id_assoc,Category.comp_id]

theorem depicted {a b : Ends C} (f g : Tangle C a b) :
    depict f = depict g ↔ Isotopic f g := by
  let S : Setoid (Tangle C a b) := ⟨Isotopic,Isotopic.refl,Isotopic.symm,Isotopic.trans⟩
  exact ⟨fun h => @Quotient.exact _ S f g h, fun h => Quot.sound h⟩

end LeanK6.Divisibility.Braiding
end
