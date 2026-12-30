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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Atoms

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

def single (s : Bool) (i : End C) : (A : Ends C) → pin i * flatten A ⟶ flatten A * pin i
  | .empty => 𝟙 _
  | .strand j o => crossing s i (j,o)
  | .beside A B => (single s i A ⊛ 𝟙 (flatten B)) ≫ (𝟙 (flatten A) ⊛ single s i B)

def cross (s : Bool) : (A B : Ends C) → flatten A * flatten B ⟶ flatten B * flatten A
  | .empty, _ => 𝟙 _
  | .strand i o, B => single s (i,o) B
  | .beside A B, E => (𝟙 (flatten A) ⊛ cross s B E) ≫ (cross s A E ⊛ 𝟙 (flatten B))

theorem cross_left (s : Bool) (A B E : Ends C) :
    cross s (A.beside B) E = (𝟙 (flatten A) ⊛ cross s B E) ≫ (cross s A E ⊛ 𝟙 (flatten B)) :=
  rfl

theorem empty_cross (s : Bool) (A : Ends C) :
    cross s .empty A = 𝟙 (flatten A) := rfl

theorem cross_empty (s : Bool) (A : Ends C) :
    cross s A .empty = 𝟙 (flatten A) := by
  induction A with
  | empty | strand => rfl
  | beside A B i j =>
    erw [cross_left,i,j,side_both,Category.id_comp]
    rfl

theorem four (f : x*u ⟶ u*x) (g : x*v ⟶ v*x) (h : y*u ⟶ u*y) (k : y*v ⟶ v*y) :
    (𝟙 x ⊛ ((h ⊛ 𝟙 v) ≫ (𝟙 u ⊛ k))) ≫ (((f ⊛ 𝟙 v) ≫ (𝟙 u ⊛ g)) ⊛ 𝟙 y) =
      (((𝟙 x ⊛ h) ≫ (f ⊛ 𝟙 y)) ⊛ 𝟙 v) ≫ (𝟙 u ⊛ ((𝟙 x ⊛ k) ≫ (g ⊛ 𝟙 y))) := by
  simp only [← pad_left,← pad_right,Category.assoc]
  rw [← pad_mix x h,← pair_pad x u,← pad_pair f v y,← exchange_assoc]
  rw [pad_pair f y v,pair_pad u x,pad_mix,pad_mix u g y]

theorem cross_right (s : Bool) (A B E : Ends C) :
    cross s A (B.beside E) = (cross s A B ⊛ 𝟙 (flatten E)) ≫ (𝟙 (flatten B) ⊛ cross s A E) := by
  induction A with
  | empty =>
    erw [empty_cross,empty_cross,empty_cross,side_both,Category.id_comp];rfl
  | strand => rfl
  | beside A F i j =>
    rw [cross_left,cross_left,cross_left,i,j]
    exact four (cross s A B) (cross s A E) (cross s F B) (cross s F E)

@[reassoc] theorem cancel (s : Bool) (A B : Ends C) :
    cross s A B ≫ cross (!s) B A = 𝟙 (flatten A * flatten B) := by
  induction A generalizing B with
  | empty =>
    erw [empty_cross,cross_empty,Category.id_comp];rfl
  | strand i o =>
    induction B with
    | empty => erw [empty_cross,cross_empty,Category.id_comp];rfl
    | strand j p => exact cancel_atom s (i,o) (j,p)
    | beside B E k l =>
      erw [cross_right,cross_left,Category.assoc,← Category.assoc (𝟙 _ ⊛ _),
        pad_left,l,side_both,Category.id_comp,pad_right,k,side_both]
      rfl
  | beside A F i j =>
    erw [cross_left,cross_right,Category.assoc,← Category.assoc (_ ⊛ 𝟙 _),
      pad_right,i,side_both,Category.id_comp,pad_left,j,side_both]
    rfl

@[reassoc] theorem undo (s : Bool) (A B : Ends C) :
    cross (!s) A B ≫ cross s B A = 𝟙 (flatten A * flatten B) := by
  simpa only [Bool.not_not] using cancel (!s) A B

end LeanK6.Divisibility.Movies
end

