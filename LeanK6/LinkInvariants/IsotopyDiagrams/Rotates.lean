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

public import LeanK6.LinkInvariants.IsotopyDiagrams.RotateCross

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

structure Rotates (A B : Ends C) (f : flatten A ⟶ flatten B)
    (g : flatten B.turn ⟶ flatten A.turn) : Prop where
  right : Bends (a:=flatten A) (b:=flatten B) (x:=flatten A.turn) (y:=flatten B.turn)
    (read (Tangle.capR A)) (read (Tangle.capR B)) f g
  left : Bends (a:=flatten B.turn) (b:=flatten A.turn) (x:=flatten B) (y:=flatten A)
    (read (Tangle.capL B)) (read (Tangle.capL A)) g f

variable {f : flatten A ⟶ flatten B} {g : flatten B.turn ⟶ flatten A.turn}

theorem Rotates.id (A : Ends C) : Rotates A A (𝟙 _) (𝟙 _) :=
  ⟨Bends.identity _,Bends.identity _⟩

theorem Rotates.seq {p : flatten B ⟶ flatten E} {q : flatten E.turn ⟶ flatten B.turn}
    (i : Rotates A B f g) (j : Rotates B E p q) : Rotates A E (f ≫ p) (q ≫ g) :=
  ⟨i.right.seq j.right,j.left.seq i.left⟩

theorem Rotates.pair {p : flatten X ⟶ flatten Y} {q : flatten Y.turn ⟶ flatten X.turn}
    (i : Rotates A B f g) (j : Rotates X Y p q) :
    Rotates (A.beside X) (B.beside Y) (f ⊛ p) (q ⊛ g) := by
  constructor
  · rw [read_capR,read_capR]
    exact i.right.pair j.right
  rw [read_capL,read_capL]
  exact j.left.pair i.left

theorem Rotates.inv {p : flatten B ⟶ flatten A} {q : flatten A.turn ⟶ flatten B.turn}
    (i : Rotates A B f g) (j : p ≫ f = 𝟙 _) (k : q ≫ g = 𝟙 _) :
    Rotates B A p q := ⟨i.right.inv j k,i.left.inv k j⟩

theorem rotate_cross (A B : Ends C) (s : Bool) :
    Rotates (A.beside B) (B.beside A) (cross s A B) (cross s A.turn B.turn) :=
  ⟨rotate_capR A B s,rotate_capL A B s⟩

theorem rotate_assoc (A B E : Ends C) :
    Rotates ((A.beside B).beside E) (A.beside (B.beside E)) (𝟙 _) (𝟙 _) := by
  constructor
  · unfold Bends
    simp only [read_capR,side_id,id_side,extend_seq,extend_twice,Category.assoc]
    erw [Category.id_comp]
  unfold Bends
  simp only [read_capL,side_id,id_side,extend_seq,extend_twice,Category.assoc]
  erw [Category.id_comp]

theorem rotate_left (A : Ends C) : Rotates (Ends.empty.beside A) A (𝟙 _) (𝟙 _) := by
  constructor
  · unfold Bends
    rw [read_capR,Tangle.capR]
    simp only [read]
    erw [side_both,side_both,side_both,Category.id_comp,Category.id_comp]
  unfold Bends
  rw [read_capL,Tangle.capL]
  simp only [read]
  erw [side_both,one_side,side_one,Category.comp_id]

theorem rotate_right (A : Ends C) : Rotates (A.beside .empty) A (𝟙 _) (𝟙 _) := by
  constructor
  · unfold Bends
    rw [read_capR,Tangle.capR]
    simp only [read]
    erw [side_both,one_side,side_one,Category.comp_id]
  unfold Bends
  rw [read_capL,Tangle.capL]
  simp only [read]
  erw [side_both,side_both,side_both,Category.id_comp]
  rfl

end LeanK6.Divisibility.Movies
end

