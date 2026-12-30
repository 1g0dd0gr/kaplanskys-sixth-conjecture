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

public import LeanK6.LinkInvariants.Braiding.Nested
public import LeanK6.LinkInvariants.Braiding.Elementary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c d u v w x y z : Row C}

open Closure

def NoBends : ∀ {A B : Ends C}, Tangle C A B → Prop
  | _, _, .stack f g => NoBends f ∧ NoBends g
  | _, _, .beside f g => NoBends f ∧ NoBends g
  | _, _, .cup _ _ => False
  | _, _, .cap _ _ => False
  | _, _, _ => True

inductive Script : List C → List C → Type
  | wires (p : List C) : Script p p
  | positive (i j : C) (p : List C) : Script (i::j::p) (j::i::p)
  | negative (i j : C) (p : List C) : Script (j::i::p) (i::j::p)
  | push (i : C) {p q : List C} : Script p q → Script (i::p) (i::q)
  | cat {p q r : List C} : Script p q → Script q r → Script p r

abbrev row (p : List C) := flatten (ends p)

theorem row_letters (p : List C) : (cells (row p)).map Prod.fst = p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change i :: (cells (row p)).map Prod.fst = i :: p
    rw [ih]

theorem row_injective : Function.Injective (row (C:=C)) :=
  Function.LeftInverse.injective (g:=fun x => (cells x).map Prod.fst) row_letters

theorem row_of_up (hx : Up x) : ∃ p : List C, x = row p := by
  refine up_rows (P:=fun x => ∃ p, x = row p) x hx ⟨[],rfl⟩ (fun t _ _ h => ?_)
  obtain ⟨l,rfl⟩ := h
  exact ⟨t::l,rfl⟩

namespace Script
variable {p q r : List C}
def draw : ∀ {p q : List C}, Script p q → Tangle C (ends p) (ends q)
  | _, _, .wires _ => .wires _
  | _, _, .positive i j p => up i j p
  | _, _, .negative i j p => down i j p
  | _, _, .push i u => .beside (.wires (.strand i true)) u.draw
  | _, _, .cat u v => .stack u.draw v.draw

theorem noBends (u : Script p q) : NoBends u.draw := by
  induction u with
  | wires => trivial
  | positive | negative => exact ⟨⟨trivial,trivial,trivial⟩,trivial⟩
  | push _ _ ih => exact ⟨trivial,ih⟩
  | cat _ _ ih ik => exact ⟨ih,ik⟩

def read (u : Script p q) : row p ⟶ row q := translate u.draw

theorem read_id (p : List C) : (wires p).read = 𝟙 (row p) := Braiding.wires _

theorem read_positive (i j : C) (p : List C) :
    (positive i j p).read = cross true (pos i) (pos j) ⊚ 𝟙 (row p) := by
  unfold read
  simp only [draw,up,Braiding.stack,Braiding.beside,Braiding.wires,Braiding.positive,assoc,assocInv]
  erw [Category.id_comp,Category.comp_id]
  rfl

theorem read_negative (i j : C) (p : List C) :
    (negative i j p).read = cross false (pos j) (pos i) ⊚ 𝟙 (row p) := by
  unfold read
  simp only [draw,down,Braiding.stack,Braiding.beside,Braiding.wires,Braiding.negative,assoc,assocInv]
  erw [Category.id_comp,Category.comp_id]
  rfl

theorem read_push (i : C) (u : Script p q) : (push i u).read = 𝟙 (pos i) ⊚ u.read := by
  unfold read
  erw [draw,Braiding.beside,Braiding.wires]
  rfl

theorem read_cat (u : Script p q) (v : Script q r) : (u.cat v).read = u.read ≫ v.read :=
  Braiding.stack _ _

end Script
end LeanK6.Divisibility.Braiding
end
