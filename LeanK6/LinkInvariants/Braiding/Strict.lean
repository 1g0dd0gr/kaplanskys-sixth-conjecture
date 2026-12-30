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

public import LeanK6.LinkInvariants.Braiding.Rows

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

structure Arrow (a b : Row C) where
  run : obj a ⟶ obj b

scoped instance : Category (Row C) where
  Hom := Arrow
  id a := ⟨𝟙 (obj a)⟩
  comp f g := ⟨f.run ≫ g.run⟩
  id_comp := by rintro _ _ ⟨f⟩; exact congrArg Arrow.mk (Category.id_comp f)
  comp_id := by rintro _ _ ⟨f⟩; exact congrArg Arrow.mk (Category.comp_id f)
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact congrArg Arrow.mk (Category.assoc f g h)

variable {a b c d u v w x y z : Row C}

def run (f : a ⟶ b) : obj a ⟶ obj b := Arrow.run f

theorem faithful {f g : a ⟶ b} (e : run f = run g) : f = g := congrArg Arrow.mk e

theorem run_id (a : Row C) : run (𝟙 a) = 𝟙 (obj a) := rfl

theorem run_comp (f : a ⟶ b) (g : b ⟶ c) : run (f ≫ g) = run f ≫ run g := rfl

@[elab_without_expected_type]
def both (f : a ⟶ b) (g : c ⟶ d) : a*c ⟶ b*d :=
  Arrow.mk ((glue a c).inv ≫ (run f ⊗ₘ run g) ≫ (glue b d).hom)

scoped infixr:85 " ⊚ " => LeanK6.Divisibility.Braiding.both

theorem run_both (f : a ⟶ b) (g : c ⟶ d) :
    run (f ⊚ g) = (glue a c).inv ≫ (run f ⊗ₘ run g) ≫ (glue b d).hom := rfl

@[reassoc]
theorem glue_both (f : a ⟶ b) (g : c ⟶ d) :
    (glue a c).hom ≫ run (f ⊚ g) = (run f ⊗ₘ run g) ≫ (glue b d).hom := by
  rw [run_both, Iso.hom_inv_id_assoc]

@[reassoc]
theorem both_comp (f : a ⟶ b) (g : c ⟶ d) (h : b ⟶ u) (k : d ⟶ v) :
    (f ⊚ g) ≫ (h ⊚ k) = (f ≫ h) ⊚ (g ≫ k) := by
  apply faithful
  simp only [run_comp,run_both, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom_assoc]

@[simp] theorem both_id (x y : Row C) : 𝟙 x ⊚ 𝟙 y = 𝟙 (x*y) := by
  apply faithful
  simp only [run_both,run_id,id_tensorHom_id,Category.id_comp,Iso.inv_hom_id]

@[simp] theorem nil_both (f : a ⟶ b) : (𝟙 (1 : Row C) ⊚ f) = f := by
  apply faithful
  apply (cancel_epi (glue 1 a).hom).mp
  rw [glue_both,run_id,glue_nil,glue_nil]
  change (𝟙 (𝟙_ (Ends C)) ⊗ₘ run f) ≫ (λ_ (obj b)).hom = _
  monoidal

@[simp] theorem both_nil (f : a ⟶ b) : (f ⊚ 𝟙 (1 : Row C)) = f := by
  apply faithful
  apply (cancel_epi (glue a 1).hom).mp
  rw [glue_both,run_id,glue_right,glue_right]
  change (run f ⊗ₘ 𝟙 (𝟙_ (Ends C))) ≫ (ρ_ (obj b)).hom = _
  monoidal

theorem both_assoc (f : a ⟶ b) (g : c ⟶ d) (h : u ⟶ v) :
    ((f ⊚ g) ⊚ h) = (f ⊚ g ⊚ h) := by
  apply faithful
  apply (cancel_epi (glue (a*c) u).hom).mp
  apply (cancel_epi ((glue a c).hom ▷ (obj u))).mp
  rw [glue_both, ← Category.assoc ((glue a c).hom ▷ _),
      ← Category.assoc ((glue a c).hom ▷ _), glue_assoc]
  calc
    _ = ((run f ⊗ₘ run g) ⊗ₘ run h) ≫
        (glue b d).hom ▷ obj v ≫ (glue (b*d) v).hom := by
      rw [whiskerRight_comp_tensorHom, glue_both, ← Category.assoc,
        tensorHom_comp_whiskerRight]
    _ = _ := by
      simp only [glue_assoc,Category.assoc,glue_both,associator_naturality_assoc,
        tensorHom_comp_whiskerLeft_assoc,whiskerLeft_comp_tensorHom_assoc]

end LeanK6.Divisibility.Braiding
end
