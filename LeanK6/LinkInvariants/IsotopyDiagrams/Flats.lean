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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Glide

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

theorem glide_assoc (A B E : Ends C) :
    Glides ((A.beside B).beside E) (A.beside (B.beside E)) (𝟙 _) := by
  intro s X
  rw [side_both,side_both,Category.id_comp,Category.comp_id]
  simp only [cross_left,← pad_left,← pad_right]
  erw [pair_pad,pad_pair,pad_mix,Category.assoc]

theorem glide_assocInv (A B E : Ends C) :
    Glides (A.beside (B.beside E)) ((A.beside B).beside E) (𝟙 _) :=
  (glide_assoc A B E).inverse (Category.id_comp _) (Category.id_comp _)

theorem glide_left (A : Ends C) : Glides (Ends.empty.beside A) A (𝟙 _) := by
  intro s X
  erw [side_both,side_both,Category.id_comp,Category.comp_id,cross_left,empty_cross,side_both,
    Category.comp_id]
  exact (one_side _).symm

theorem glide_leftInv (A : Ends C) : Glides A (Ends.empty.beside A) (𝟙 _) :=
  (glide_left A).inverse (Category.id_comp _) (Category.id_comp _)

theorem glide_right (A : Ends C) : Glides (A.beside .empty) A (𝟙 _) := by
  intro s X
  erw [side_both,side_both,Category.id_comp,Category.comp_id,cross_left,empty_cross,side_both,
    Category.id_comp]
  exact (side_one _).symm

theorem glide_rightInv (A : Ends C) : Glides A (A.beside .empty) (𝟙 _) :=
  (glide_right A).inverse (Category.id_comp _) (Category.id_comp _)

end LeanK6.Divisibility.Movies
end

