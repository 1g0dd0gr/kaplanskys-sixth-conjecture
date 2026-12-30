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
public import LeanK6.LinkInvariants.GeneralPosition.Determinacy
public import LeanK6.LinkInvariants.FramedLinks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links

variable {C : Type}

def label (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (i : V) : Ends C :=
  .strand (color i) (up σ y i)

def row (F : V → Ends C) : List V → Ends C
  | [] => .empty
  | i :: l => .beside (F i) (row F l)

def block (F : V → Ends C) : List V → Ends C
  | [] => .empty
  | [i] => F i
  | i :: j :: l => .beside (F i) (block F (j :: l))

def separate (F : V → Ends C) (right : List V) :
    ∀ m : List V, Tangle C (row F (m ++ right)) ((block F m).beside (row F right))
  | [] => .leftInv _
  | [_] => .wires _
  | i :: j :: l => .stack (.beside (.wires (F i)) (separate F right (j :: l))) (.assocInv _ _ _)

def combine (F : V → Ends C) (right : List V) :
    ∀ m : List V, Tangle C ((block F m).beside (row F right)) (row F (m ++ right))
  | [] => .left _
  | [_] => .wires _
  | i :: j :: l => .stack (.assoc _ _ _) (.beside (.wires (F i)) (combine F right (j :: l)))

def besideLeft (F : V → Ends C) {s t : List V} (p : Tangle C (row F s) (row F t)) :
    ∀ l : List V, Tangle C (row F (l ++ s)) (row F (l ++ t))
  | [] => p
  | i :: l => .beside (.wires (F i)) (besideLeft F p l)

def surround (F : V → Ends C) (e : Event V)
    (p : Tangle C (block F e.move.src) (block F e.move.tgt)) :
    Tangle C (row F e.src) (row F e.tgt) := by
  unfold Event.src Event.tgt
  rw [List.append_assoc,List.append_assoc]
  exact besideLeft F
    ((separate F e.right e.move.src).stack
      ((p.beside (.wires (row F e.right))).stack (combine F e.right e.move.tgt))) e.left

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {t : ℝ} {i j : V}

def drawCup (hc : color i = color j) (ho : up σ y j = !up σ y i) :
    Tangle C (block (label σ y color) []) (block (label σ y color) [i,j]) := by
  change Tangle C .empty
    ((Ends.strand (color i) (up σ y i)).beside (.strand (color j) (up σ y j)))
  rw [← hc,ho]
  exact .cup (color i) (up σ y i)

def drawCap (hc : color i = color j) (ho : up σ y i = !up σ y j) :
    Tangle C (block (label σ y color) [i,j]) (block (label σ y color) []) := by
  change Tangle C
    ((Ends.strand (color i) (up σ y i)).beside (.strand (color j) (up σ y j))) .empty
  rw [hc,ho]
  exact .cap (color j) (up σ y j)

def drawPass (hc : color i = color j) (ho : up σ y i = up σ y j) :
    Tangle C (block (label σ y color) [i]) (block (label σ y color) [j]) := by
  change Tangle C (.strand (color i) (up σ y i)) (.strand (color j) (up σ y j))
  rw [← hc,← ho]
  exact .wires _

inductive Primitive (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) :
    (m : Move V) →
      Tangle C (block (label σ y color) m.src) (block (label σ y color) m.tgt) → Prop where
  | cup (v i j : V) (inc : Incident σ v i j)
      (hc : color i = color j) (ho : up σ y j = !up σ y i) :
      Primitive σ y color (.birth v i j) (drawCup hc ho)
  | cap (v i j : V) (inc : Incident σ v i j)
      (hc : color i = color j) (ho : up σ y i = !up σ y j) :
      Primitive σ y color (.death v i j) (drawCap hc ho)
  | straight (v i j : V) (inc : Incident σ v i j)
      (hc : color i = color j) (ho : up σ y i = up σ y j) :
      Primitive σ y color (.pass v i j) (drawPass hc ho)
  | over (i j : V) :
      Primitive σ y color (.cross i j true)
        (.over (label σ y color i) (label σ y color j))
  | under (i j : V) :
      Primitive σ y color (.cross i j false)
        (.under (label σ y color i) (label σ y color j))

theorem AtMove.primitive {m : Move V} (a : AtMove σ x y z t m)
    (hc : ∀ i, color (σ i) = color i) : ∃ p, Primitive σ y color m p := by
  cases a with
  | birth v i j yt inc hi hj =>
    exact ⟨_,.cup v i j inc (inc.color hc) (inc.up_birth yt hi hj)⟩
  | death v i j yt inc hi hj =>
    exact ⟨_,.cap v i j inc (inc.color hc) (inc.up_death yt hi hj)⟩
  | pass v i j yt inc hi hj =>
    exact ⟨_,.straight v i j inc (inc.color hc) (inc.up_pass yt hi hj)⟩
  | cross i j over =>
    cases over
    · exact ⟨_,.under i j⟩
    · exact ⟨_,.over i j⟩

theorem Primitive.unique {m : Move V} {p q} (a : Primitive σ y color m p)
    (b : Primitive σ y color m q) : p = q := by
  cases a <;> cases b <;> rfl

end LeanK6.Divisibility.LinkPosition
end

