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

public import LeanK6.LinkInvariants.Braiding.Frames

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

open MonoidalCategory BraidedCategory

variable {a b c d u v w x y z : Row C}

def swap (s : Bool) (a b : Ends C) : a ⊗ b ⟶ b ⊗ a :=
  if s then (β_ a b).hom else (β_ b a).inv

def cross (s : Bool) (a b : Row C) : a*b ⟶ b*a :=
  Arrow.mk ((glue a b).inv ≫ swap s (obj a) (obj b) ≫ (glue b a).hom)

theorem run_cross (s : Bool) (a b : Row C) :
    run (cross s a b) = (glue a b).inv ≫ swap s (obj a) (obj b) ≫ (glue b a).hom := rfl

@[reassoc] theorem swap_natural {A B D E : Ends C} (s : Bool) (f : A ⟶ B) (g : D ⟶ E) :
    (f ⊗ₘ g) ≫ swap s B E = swap s A D ≫ (g ⊗ₘ f) := by
  cases s
  · exact braiding_inv_naturality f g
  · exact braiding_naturality f g

@[reassoc] theorem natural (s : Bool) (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊚ g) ≫ cross s b d = cross s a c ≫ (g ⊚ f) := by
  apply faithful
  simp only [run_comp,run_both,run_cross,Category.assoc,Iso.hom_inv_id_assoc,swap_natural_assoc]

@[reassoc] theorem cancel (s : Bool) (a b : Row C) :
    cross s a b ≫ cross (!s) b a = 𝟙 (a*b) := by
  apply faithful
  cases s <;> simp only [run_comp,run_cross,run_id,swap,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,Category.assoc,Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id]

theorem Frame.bring_swap {A B : Ends C} (i : Frame a A) (j : Frame b B) (s : Bool) :
    (i.product j).bring (j.product i) (swap s A B) = cross s a b := by
  apply faithful
  simp only [run_bring,product_hom,product_inv,run_cross,Category.assoc,swap_natural_assoc,
    tensorHom_comp_tensorHom_assoc,Iso.hom_inv_id,id_tensorHom_id,Category.id_comp]

theorem nil_cross (s : Bool) (a : Row C) : cross s 1 a = 𝟙 a := by
  apply faithful
  apply (cancel_epi (glue 1 a).hom).mp
  erw [run_cross, run_id, Iso.hom_inv_id_assoc, glue_right,glue_nil,Category.comp_id]
  change swap s (𝟙_ (Ends C)) (obj a) ≫ (ρ_ (obj a)).hom = _
  cases s
  · change (β_ (obj a) (𝟙_ (Ends C))).inv ≫ (ρ_ _).hom = _
    rw [braiding_inv_tensorUnit_right,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · exact braiding_rightUnitor _

theorem cross_nil (s : Bool) (a : Row C) : cross s a 1 = 𝟙 a := by
  have h := cancel s a 1
  erw [nil_cross,Category.comp_id] at h
  exact h

end LeanK6.Divisibility.Braiding
end
