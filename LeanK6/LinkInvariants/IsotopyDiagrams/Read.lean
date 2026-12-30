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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Triple

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

variable {A B E F X Y Z : Ends C}

def read : {a b : Ends C} → Tangle C a b → (flatten a ⟶ flatten b)
  | _,_,.wires _ => 𝟙 _
  | _,_,.stack f g => read f ≫ read g
  | _,_,.beside f g => read f ⊛ read g
  | _,_,.assoc _ _ _ => 𝟙 _
  | _,_,.assocInv _ _ _ => 𝟙 _
  | _,_,.left _ => 𝟙 _
  | _,_,.leftInv _ => 𝟙 _
  | _,_,.right _ => 𝟙 _
  | _,_,.rightInv _ => 𝟙 _
  | _,_,.over a b => cross true a b
  | _,_,.under a b => cross false a b
  | _,_,.cup i o => cup (i,o)
  | _,_,.cap i o => cap (i,o)

theorem glide (f : Tangle C A B) : Glides A B (read f) := by
  induction f with
  | wires => exact .id _
  | stack _ _ i j => exact i.seq j
  | beside _ _ i j => exact i.pair j
  | assoc => exact glide_assoc _ _ _
  | assocInv => exact glide_assocInv _ _ _
  | left => exact glide_left _
  | leftInv => exact glide_leftInv _
  | right => exact glide_right _
  | rightInv => exact glide_rightInv _
  | over => exact glide_over _ _
  | under => exact glide_under _ _
  | cup => exact glide_cup _ _
  | cap => exact glide_cap _ _

theorem read_stack (f : Tangle C A B) (g : Tangle C B E) :
    read (f.stack g) = read f ≫ read g := rfl

theorem read_beside (f : Tangle C A B) (g : Tangle C X Y) :
    read (f.beside g) = (read f ⊛ read g) := rfl

theorem read_turnR (f : Tangle C A B) :
    read f.turnR = (𝟙 (flatten B.turn) ⊛ read (Tangle.cupR A)) ≫
      (𝟙 (flatten B.turn) ⊛ read f ⊛ 𝟙 (flatten A.turn)) ≫
      (read (Tangle.capR B) ⊛ 𝟙 (flatten A.turn)) := by
  simp only [Tangle.turnR,read]
  erw [Category.id_comp,Category.comp_id,Category.comp_id,Category.assoc]

theorem read_turnL (f : Tangle C A B) :
    read f.turnL = (read (Tangle.cupL A) ⊛ 𝟙 (flatten B.turn)) ≫
      ((𝟙 (flatten A.turn) ⊛ read f) ⊛ 𝟙 (flatten B.turn)) ≫
      (𝟙 (flatten A.turn) ⊛ read (Tangle.capL B)) := by
  simp only [Tangle.turnL,read]
  erw [Category.id_comp,Category.comp_id,Category.comp_id,Category.assoc]

theorem read_cupR (A B : Ends C) :
    read (Tangle.cupR (A.beside B)) =
    read (Tangle.cupR A) ≫ ((𝟙 (flatten A) ⊛ read (Tangle.cupR B)) ⊛ 𝟙 (flatten A.turn)) := by
  rw [Tangle.cupR]
  simp only [read]
  erw [Category.id_comp,side_both,Category.comp_id,Category.comp_id]

theorem read_cupL (A B : Ends C) :
    read (Tangle.cupL (A.beside B)) =
    read (Tangle.cupL B) ≫ ((𝟙 (flatten B.turn) ⊛ read (Tangle.cupL A)) ⊛ 𝟙 (flatten B)) := by
  rw [Tangle.cupL]
  simp only [read]
  erw [Category.id_comp,side_both,Category.comp_id,Category.comp_id]

theorem read_capR (A B : Ends C) :
    read (Tangle.capR (A.beside B)) =
    ((𝟙 (flatten B.turn) ⊛ read (Tangle.capR A)) ⊛ 𝟙 (flatten B)) ≫ read (Tangle.capR B) := by
  rw [Tangle.capR]
  simp only [read]
  erw [Category.comp_id,side_both,Category.id_comp,Category.id_comp]

theorem read_capL (A B : Ends C) :
    read (Tangle.capL (A.beside B)) =
    ((𝟙 (flatten A) ⊛ read (Tangle.capL B)) ⊛ 𝟙 (flatten A.turn)) ≫ read (Tangle.capL A) := by
  rw [Tangle.capL]
  simp only [read]
  erw [Category.comp_id,side_both,Category.id_comp,Category.id_comp]

end LeanK6.Divisibility.Movies
end

