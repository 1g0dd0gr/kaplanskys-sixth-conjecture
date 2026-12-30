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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Flats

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

theorem other_square (f : a ⟶ b) {p : a*x ⟶ x*a} {q : b*x ⟶ x*b} {r : x*a ⟶ a*x}
    {t : x*b ⟶ b*x} (i : p ≫ r = 𝟙 (a*x)) (j : t ≫ q = 𝟙 (x*b))
    (e : (𝟙 x ⊛ f) ≫ t = r ≫ (f ⊛ 𝟙 x)) :
    (f ⊛ 𝟙 x) ≫ q = p ≫ (𝟙 x ⊛ f) := by
  calc
    _ = p ≫ r ≫ (f ⊛ 𝟙 x) ≫ q := by rw [← Category.assoc,i,Category.id_comp]
    _ = _ := by rw [← Category.assoc r,← e,Category.assoc,j,Category.comp_id]

theorem glide_over_atom (i j : C) (o u : Bool) :
    Glides ((Ends.strand i o).beside (.strand j u)) ((Ends.strand j u).beside (.strand i o))
      (crossing true (i,o) (j,u)) := by
  apply glide_one
  intro s k p
  let a := Ends.strand i o
  let b := Ends.strand j u
  let c := Ends.strand k p
  cases s with
  | true =>
    rw [cross_left,cross_left,Category.assoc]
    exact triple (i,o) (j,u) (k,p)
  | false =>
    apply other_square _ (cancel false (a.beside b) c) (cancel true c (b.beside a))
    rw [cross_right,cross_right,Category.assoc]
    exact (triple (k,p) (i,o) (j,u)).symm

theorem glide_over_left (A B E : Ends C)
    (i : Glides (A.beside E) (E.beside A) (cross true A E))
    (j : Glides (B.beside E) (E.beside B) (cross true B E)) :
    Glides ((A.beside B).beside E) (E.beside (A.beside B)) (cross true (A.beside B) E) := by
  have h := ((((glide_assoc A B E).seq ((Glides.id A).pair j)).seq
    (glide_assocInv A E B)).seq (i.pair (Glides.id B))).seq (glide_assoc E A B)
  erw [Category.id_comp,Category.comp_id,Category.comp_id] at h
  exact h

theorem glide_over_right (A B E : Ends C)
    (i : Glides (A.beside B) (B.beside A) (cross true A B))
    (j : Glides (A.beside E) (E.beside A) (cross true A E)) :
    Glides (A.beside (B.beside E)) ((B.beside E).beside A) (cross true A (B.beside E)) := by
  have h := ((((glide_assocInv A B E).seq (i.pair (Glides.id E))).seq
    (glide_assoc B A E)).seq ((Glides.id B).pair j)).seq (glide_assocInv B E A)
  erw [Category.id_comp,Category.comp_id,Category.comp_id] at h
  rw [cross_right]
  exact h

theorem glide_over (A B : Ends C) :
    Glides (A.beside B) (B.beside A) (cross true A B) := by
  induction A with
  | empty =>
    have k := (glide_left B).seq (glide_rightInv B)
    rw [Category.id_comp] at k
    exact k
  | strand i o =>
    induction B with
    | empty =>
      have k := (glide_right (.strand i o)).seq (glide_leftInv _)
      rw [Category.id_comp] at k
      exact k
    | strand j p => exact glide_over_atom i j o p
    | beside B E m n => exact glide_over_right _ _ _ m n
  | beside A F m n => exact glide_over_left _ _ _ m n

theorem glide_under (A B : Ends C) :
    Glides (A.beside B) (B.beside A) (cross false A B) :=
  (glide_over B A).inverse (cancel true B A) (cancel false A B)

end LeanK6.Divisibility.Movies
end

