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
public import LeanK6.LinkInvariants.HeightOrdering.Diagram
public import LeanK6.LinkInvariants.GeneralPosition.Twisted
public import LeanK6.LinkInvariants.Braiding.Translate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event)

variable {V : Type*}

def Respects (depth : V → ℤ) : Move V → Prop
  | .birth _ i j | .death _ i j | .pass _ i j => depth i = depth j
  | .cross i j over => HigherOver (depth i) (depth j) over

def selected (depth : V → ℤ) (P : Mask) : Move V → Bool
  | .birth _ i j | .death _ i j | .pass _ i j | .cross i j _ => P (depth i) && P (depth j)

def restrict (depth : V → ℤ) (P : Mask) (s : List V) := s.filter fun i => P (depth i)

def cut (depth : V → ℤ) (P : Mask) (e : Event V) : Event V :=
  { e with left := restrict depth P e.left, right := restrict depth P e.right }

def restrictEvents (depth : V → ℤ) (P : Mask) (es : List (Event V)) : List (Event V) :=
  (es.filter fun e => selected depth P e.move).map (cut depth P)

variable (F : V → Ends C) (depth : V → ℤ)

def atom (i : V) : Port C := .atom (depth i) (flatten (F i))

def rowPort : List V → Port C
  | [] => .empty
  | i :: l => .join (atom F depth i) (rowPort l)

def blockPort : List V → Port C
  | [] => .empty
  | [i] => atom F depth i
  | i :: j :: l => .join (atom F depth i) (blockPort (j :: l))

abbrev port (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (d : V → ℤ) :=
  rowPort (LinkPosition.label σ y color) d

theorem rowPort_view (P : Mask) (s : List V) :
    (rowPort F depth s).view P = flatten (LinkPosition.row F (restrict depth P s)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases h : P (depth i) <;>
      simp only [rowPort, atom, Port.view, h, ih, restrict, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte, LinkPosition.row, flatten]
    rfl

theorem rowPort_full (s : List V) :
    (rowPort F depth s).full = flatten (LinkPosition.row F s) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change flatten (F i) * (rowPort F depth s).full = flatten (F i) * flatten (LinkPosition.row F s)
    rw [ih]

theorem blockPort_full (s : List V) :
    (blockPort F depth s).full = flatten (LinkPosition.block F s) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases s with
    | nil => rfl
    | cons j s =>
      change flatten (F i) * (blockPort F depth (j :: s)).full =
        flatten (F i) * flatten (LinkPosition.block F (j :: s))
      rw [ih]

theorem restrict_append (P : Mask) (s t : List V) :
    restrict depth P (s ++ t) = restrict depth P s ++ restrict depth P t :=
  List.filter_append s t

theorem restrict_selected (P : Mask) (m : Move V) (h : selected depth P m = true) :
    restrict depth P m.src = m.src ∧ restrict depth P m.tgt = m.tgt := by
  cases m <;> simp only [selected, Bool.and_eq_true] at h <;>
    simp [Move.src, Move.tgt, restrict, h.1, h.2]

theorem restrict_unselected (P : Mask) (m : Move V)
    (hm : Respects depth m) (h : selected depth P m = false) :
    restrict depth P m.src = restrict depth P m.tgt := by
  cases m with
  | cross i j s =>
    cases hi : P (depth i) <;> cases hj : P (depth j) <;>
      simp [selected, hi, hj, Move.src, Move.tgt, restrict] at h ⊢
  | birth | death | pass =>
    simp only [Respects] at hm
    simp only [selected, hm, Bool.and_self] at h
    simp [Move.src, Move.tgt, restrict, hm, h]

theorem cut_selected (P : Mask) (e : Event V) (h : selected depth P e.move = true) :
    restrict depth P e.src = (cut depth P e).src ∧
    restrict depth P e.tgt = (cut depth P e).tgt := by
  obtain ⟨hs,ht⟩ := restrict_selected depth P e.move h
  simp only [Event.src, Event.tgt, cut, restrict_append, hs, ht, and_self]

theorem cut_unselected (P : Mask) (e : Event V) (hm : Respects depth e.move)
    (h : selected depth P e.move = false) :
    restrict depth P e.src = restrict depth P e.tgt := by
  simp only [Event.src, Event.tgt, restrict_append, restrict_unselected depth P e.move hm h]

end LeanK6.Divisibility.Layering
end

