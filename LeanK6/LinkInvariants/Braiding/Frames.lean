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

public import LeanK6.LinkInvariants.Braiding.Strict

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

open MonoidalCategory
variable {a b c d u v w x y z : Row C}

structure Frame (x : Row C) (A : Ends C) where
  iso : obj x ≅ A

namespace Frame
variable {A B D E F G : Ends C} (i : Frame a A) (j : Frame b B) (k : Frame c D)

def base (a : Row C) : Frame a (obj a) := ⟨Iso.refl _⟩

def empty : Frame (1 : Row C) (Ends.empty) := base _

def atom (t : C) (o : Bool) : Frame (strand t o) (.strand t o) :=
  ⟨ρ_ (Ends.strand t o)⟩

def product : Frame (a*b) (A.beside B) :=
  ⟨(glue a b).symm ≪≫ (i.iso ⊗ᵢ j.iso)⟩

def bring (f : A ⟶ B) : a ⟶ b := Arrow.mk (i.iso.hom ≫ f ≫ j.iso.inv)

theorem run_bring (f : A ⟶ B) : run (i.bring j f) = i.iso.hom ≫ f ≫ j.iso.inv := rfl

@[simp] theorem bring_id : i.bring i (𝟙 _) = 𝟙 a := by
  apply faithful
  rw [run_bring,Category.id_comp,Iso.hom_inv_id,run_id]

theorem bring_comp (f : A ⟶ B) (g : B ⟶ D) :
    i.bring k (f ≫ g) = i.bring j f ≫ j.bring k g := by
  apply faithful
  simp only [run_comp,run_bring,Category.assoc,Iso.inv_hom_id_assoc]

theorem product_hom :
    (i.product j).iso.hom = (glue a b).inv ≫ (i.iso.hom ⊗ₘ j.iso.hom) := rfl

theorem product_inv :
    (i.product j).iso.inv = (i.iso.inv ⊗ₘ j.iso.inv) ≫ (glue a b).hom := rfl

theorem bring_both (l : Frame d E) (f : A ⟶ B) (g : D ⟶ E) :
    (i.product k).bring (j.product l) (f ⊗ₘ g) = i.bring j f ⊚ k.bring l g := by
  apply faithful
  simp only [run_both,run_bring,product_hom,product_inv,Category.assoc,tensorHom_comp_tensorHom_assoc]

theorem bring_identity {i : Frame a A} {j : Frame a B} {f : A ⟶ B}
    (h : i.iso.hom ≫ f = j.iso.hom) : i.bring j f = 𝟙 a := by
  apply faithful
  rw [run_bring, ← Category.assoc,h,Iso.hom_inv_id,run_id]

theorem bring_inverse {i : Frame a A} {j : Frame a B} (u : A ≅ B)
    (h : i.bring j u.hom = 𝟙 a) : j.bring i u.inv = 𝟙 a := by
  have e := bring_comp i j i u.hom u.inv
  rw [u.hom_inv_id,bring_id,h,Category.id_comp] at e
  exact e.symm

theorem bring_left : (empty.product i).bring i (λ_ A).hom = 𝟙 a := by
  apply bring_identity
  rw [product_hom, Category.assoc]
  apply (cancel_epi (glue 1 a).hom).mp
  rw [Iso.hom_inv_id_assoc,glue_nil]
  change (𝟙 (𝟙_ (Ends C)) ⊗ₘ i.iso.hom) ≫ (λ_ A).hom = _
  monoidal

theorem bring_right : (i.product empty).bring i (ρ_ A).hom = 𝟙 a := by
  apply bring_identity
  rw [product_hom, Category.assoc]
  apply (cancel_epi (glue a 1).hom).mp
  rw [Iso.hom_inv_id_assoc,glue_right]
  change (i.iso.hom ⊗ₘ 𝟙 (𝟙_ (Ends C))) ≫ (ρ_ A).hom = _
  monoidal

theorem bring_assoc :
    ((i.product j).product k).bring (i.product (j.product k)) (α_ A B D).hom =
      𝟙 (a*b*c) := by
  apply bring_identity
  apply (cancel_epi (glue (a*b) c).hom).mp
  apply (cancel_epi ((glue a b).hom ▷ obj c)).mp
  have h : (glue a b).hom ≫ (i.product j).iso.hom = i.iso.hom ⊗ₘ j.iso.hom := by
    rw [product_hom,Iso.hom_inv_id_assoc]
  have k' : (glue b c).hom ≫ (j.product k).iso.hom = j.iso.hom ⊗ₘ k.iso.hom := by
    rw [product_hom,Iso.hom_inv_id_assoc]
  conv_rhs => rw [← Category.assoc,glue_assoc]
  rw [product_hom,product_hom i (j.product k)]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,whiskerRight_comp_tensorHom_assoc,
    whiskerLeft_comp_tensorHom,h,k',associator_naturality]

end Frame

end LeanK6.Divisibility.Braiding
end
