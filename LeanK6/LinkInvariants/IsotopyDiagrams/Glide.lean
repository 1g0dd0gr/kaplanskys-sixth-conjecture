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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Square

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

variable {f : flatten A ⟶ flatten B} {g : flatten B ⟶ flatten E}
    {h : flatten X ⟶ flatten Y}

theorem Glides.id (A : Ends C) : Glides A A (𝟙 _) := by
  intro s E
  rw [side_both,side_both,Category.comp_id,Category.id_comp]

theorem Glides.left (i : Glides A B f) (s : Bool) (E : Ends C) :
    (𝟙 (flatten E) ⊛ f) ≫ cross s E B = cross s E A ≫ (f ⊛ 𝟙 (flatten E)) :=
  flip_square f (cancel s E A) (undo s B E) (i (!s) E)

theorem Glides.inverse (i : Glides A B f) {m : flatten B ⟶ flatten A}
    (j : f ≫ m = 𝟙 _) (k : m ≫ f = 𝟙 _) : Glides B A m :=
  fun s E => reversed f j k _ _ (i s E)

theorem Glides.seq (i : Glides A B f) (j : Glides B E g) : Glides A E (f ≫ g) := by
  intro s K
  rw [← pad_right,← pad_left,Category.assoc,j,← Category.assoc,i,Category.assoc]

theorem Glides.pair (i : Glides A B f) (j : Glides X Y h) :
    Glides (A.beside X) (B.beside Y) (f ⊛ h) := by
  intro s E
  rw [cross_left,cross_left]
  exact horizontal f h (i s E) (j s E)

theorem Glides.natural (i : Glides A B f) (j : Glides X Y h) (s : Bool) :
    (f ⊛ h) ≫ cross s B Y = cross s A X ≫ (h ⊛ f) := by
  rw [← side_lr,Category.assoc,j.left,← Category.assoc,i,Category.assoc,side_rl]

theorem glide_one (A B : Ends C) (f : flatten A ⟶ flatten B)
    (i : ∀ s j o, (f ⊛ 𝟙 (strand j o)) ≫ cross s B (.strand j o) =
      cross s A (.strand j o) ≫ (𝟙 (strand j o) ⊛ f)) : Glides A B f := by
  intro s E
  induction E with
  | empty =>
    erw [cross_empty,cross_empty,Category.comp_id,Category.id_comp]
    exact (side_one f).trans (one_side f).symm
  | strand => exact i _ _ _
  | beside X Y k l =>
    rw [cross_right,cross_right]
    exact vertical f k l

theorem glide_cup (j : C) (o : Bool) :
    Glides .empty ((Ends.strand j o).beside (.strand j (!o))) (cup (j,o)) := by
  apply glide_one
  intro s k p
  change _ ≫ (𝟙 (pin (j,o)) ⊛ crossing s (flip (j,o)) (k,p)) ≫
      (crossing s (j,o) (k,p) ⊛ 𝟙 (pin (flip (j,o)))) = 𝟙 (pin (k,p)) ≫ _
  erw [below_assoc,pad_right,cancel_back,side_both,Category.comp_id,Category.id_comp]

theorem glide_cap (j : C) (o : Bool) :
    Glides ((Ends.strand j (!o)).beside (.strand j o)) .empty (cap (j,o)) := by
  apply glide_one
  intro s k p
  change _ ≫ 𝟙 (pin (k,p)) =
    ((𝟙 (pin (flip (j,o))) ⊛ crossing s (j,o) (k,p)) ≫
      (crossing s (flip (j,o)) (k,p) ⊛ 𝟙 (pin (j,o)))) ≫ _
  rw [Category.assoc]
  erw [above,pad_left_assoc,cancel_atom,side_both,Category.id_comp,Category.comp_id]

end LeanK6.Divisibility.Movies
end

