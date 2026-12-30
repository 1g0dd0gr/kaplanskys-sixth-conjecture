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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Rotates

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

theorem Dual.bend_in {i : (1 : Row C) ⟶ a*x} {p : x*a ⟶ (1 : Row C)}
    (h : Dual a x i p) (t : a*x ⟶ (1 : Row C)) :
    Bends (x:=1) (a:=1) (y:=a*x) (b:=a*x) (𝟙 _) (inset a p x ≫ t) i t := by
  rw [Bends,inset,pair_pad,pad_mix,← Category.assoc,pad_left,h.zag]
  erw [side_both,side_one]
  erw [Category.id_comp,Category.comp_id]

theorem Dual.bend_out {i : (1 : Row C) ⟶ a*x} {p : x*a ⟶ (1 : Row C)}
    (h : Dual a x i p) (t : a*x ⟶ (1 : Row C)) :
    Bends (x:=a*x) (a:=a*x) (y:=1) (b:=1) (inset a p x ≫ t) (𝟙 _) t i := by
  rw [Bends,inset,pad_pair,← Category.assoc,pad_right,h.zig]
  erw [side_both,one_side]
  erw [Category.id_comp,Category.comp_id]

theorem rotate_cup (i : C) (o : Bool) :
    ∃ g, Rotates .empty ((Ends.strand i o).beside (.strand i (!o))) (cup (i,o)) g := by
  cases o
  · refine ⟨cap (i,true),?_,?_⟩
    · rw [read_capR]
      exact (dual_pin (i,false)).bend_in (cap (i,true))
    rw [read_capL]
    exact (dual_pin (i,false)).bend_out (cap (i,true))
  · refine ⟨cap (i,false),?_,?_⟩
    · rw [read_capR]
      exact (dual_pin (i,true)).bend_in (cap (i,false))
    rw [read_capL]
    exact (dual_pin (i,true)).bend_out (cap (i,false))

theorem rotate_cap (i : C) (o : Bool) :
    ∃ g, Rotates ((Ends.strand i (!o)).beside (.strand i o)) .empty (cap (i,o)) g := by
  cases o
  · refine ⟨cup (i,true),?_,?_⟩
    · rw [read_capR]
      exact (dual_pin (i,true)).bend_out (cap (i,false))
    rw [read_capL]
    exact (dual_pin (i,true)).bend_in (cap (i,false))
  · refine ⟨cup (i,false),?_,?_⟩
    · rw [read_capR]
      exact (dual_pin (i,false)).bend_out (cap (i,true))
    rw [read_capL]
    exact (dual_pin (i,false)).bend_in (cap (i,true))

theorem rotates (f : Tangle C A B) : ∃ g, Rotates A B (read f) g := by
  induction f with
  | wires => exact ⟨_,.id _⟩
  | stack _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.seq k⟩
  | beside _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.pair k⟩
  | assoc => exact ⟨_,rotate_assoc _ _ _⟩
  | assocInv A B E =>
    exact ⟨𝟙 _,(rotate_assoc A B E).inv (Category.id_comp _) (Category.id_comp _)⟩
  | left => exact ⟨_,rotate_left _⟩
  | leftInv A =>
    exact ⟨𝟙 _,(rotate_left A).inv (Category.id_comp _) (Category.id_comp _)⟩
  | right => exact ⟨_,rotate_right _⟩
  | rightInv A =>
    exact ⟨𝟙 _,(rotate_right A).inv (Category.id_comp _) (Category.id_comp _)⟩
  | over => exact ⟨_,rotate_cross _ _ true⟩
  | under => exact ⟨_,rotate_cross _ _ false⟩
  | cup => exact rotate_cup _ _
  | cap => exact rotate_cap _ _

end LeanK6.Divisibility.Movies
end

