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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Bends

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

theorem over_cap {p : flatten X * flatten A ⟶ (1 : Row C)}
    (h : Glides (X.beside A) .empty p) (s : Bool) (Y : Ends C) :
    (cross s X Y ⊛ 𝟙 (flatten A)) ≫ (𝟙 (flatten Y) ⊛ p) =
    (𝟙 (flatten X) ⊛ cross (!s) Y A) ≫ (p ⊛ 𝟙 (flatten Y)) := by
  have e := congrArg ((𝟙 (flatten X) ⊛ cross (!s) Y A) ≫ ·) (h s Y)
  rw [cross_left,empty_cross] at e
  erw [Category.comp_id,Category.assoc (𝟙 (flatten X) ⊛ cross s _ _),pad_left_assoc,undo,
    side_both,Category.id_comp] at e
  exact e.symm

theorem rotate_row {p : flatten X * flatten A ⟶ (1 : Row C)}
    {q : flatten Y * flatten B ⟶ (1 : Row C)}
    (h : Glides (X.beside A) .empty p) (k : Glides (Y.beside B) .empty q) (s : Bool) :
    Bends (a:=flatten A * flatten B) (b:=flatten B * flatten A)
      (x:=flatten Y * flatten X) (y:=flatten X * flatten Y)
      (inset (flatten Y) p (flatten B) ≫ q)
      (inset (flatten X) q (flatten A) ≫ p) (cross s A B) (cross s X Y) := by
  have u := over_cap h s Y
  have v := over_cap k (!s) A
  rw [Bool.not_not] at v
  rw [Bends,inset,inset,pair_pad,pad_pair (cross s _ _),← Category.assoc,← Category.assoc,
    pad_mix (flatten X) q,pad_left,← v,pad_right,u,← pad_left,← pad_right]
  rw [pad_mix (flatten X) (cross (!s) Y A),Category.assoc,Category.assoc]
  rw [← pair_pad (flatten X) (flatten A),← pad_pair p,gather p q]

theorem rotate_capR (A B : Ends C) (s : Bool) :
    Bends (a:=flatten (A.beside B)) (b:=flatten (B.beside A))
      (x:=flatten (A.beside B).turn) (y:=flatten (B.beside A).turn)
      (read (Tangle.capR (A.beside B))) (read (Tangle.capR (B.beside A)))
      (cross s A B) (cross s A.turn B.turn) := by
  rw [read_capR,read_capR]
  exact rotate_row (glide (Tangle.capR A)) (glide (Tangle.capR B)) s

theorem rotate_capL (A B : Ends C) (s : Bool) :
    Bends (a:=flatten (B.beside A).turn) (b:=flatten (A.beside B).turn)
      (x:=flatten (B.beside A)) (y:=flatten (A.beside B))
      (read (Tangle.capL (B.beside A))) (read (Tangle.capL (A.beside B)))
      (cross s A.turn B.turn) (cross s A B) := by
  rw [read_capL,read_capL]
  exact rotate_row (glide (Tangle.capL A)) (glide (Tangle.capL B)) s

end LeanK6.Divisibility.Movies
end

