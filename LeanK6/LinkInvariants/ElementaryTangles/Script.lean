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

public import LeanK6.LinkInvariants.ElementaryTangles.Nest
public import LeanK6.LinkInvariants.ElementaryTangles.Recording
public import LeanK6.LinkInvariants.Braiding.BraidClosure
public import LeanK6.LinkInvariants.ClosedBraids.Words

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tokens
open Braiding Layering LeanK6.Statements.Links CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type} {a b c d x y z : Row C}


open SpatialBraid
variable {m : ℕ} {p q : List C}

def symbol (C : Type) (e : Letter m) : Token C := (e.edge.i,.switch e.over)

theorem symbol_shift (C : Type) :
    (symbol C (m:=m+1)) ∘ SpatialBraid.shift = shift 1 ∘ (symbol C (m:=m)) := by
  funext e
  simp [symbol,SpatialBraid.shift,shift,add_comm]

theorem script_sequence (u : Script p q) (m : ℕ) (h : p.length = m) :
    Sequence ((letters u m h).map (symbol C)) u.read := by
  induction u generalizing m with
  | wires p =>
    rw [Script.read_id,letters,List.map_nil]
    exact .empty _
  | positive i j p =>
    rw [Script.read_positive]
    exact (Sequence.atom (.swap true i j true true)).right _
  | negative i j p =>
    rw [Script.read_negative]
    exact (Sequence.atom (.swap false j i true true)).right _
  | push i u ih =>
    subst m
    erw [Script.read_push,letters,List.map_map,symbol_shift,← List.map_map]
    exact (ih _ rfl).left (pos i)
  | cat u v ih ik =>
    rw [Script.read_cat,letters,List.map_append]
    exact (ih _ _).append (ik _ _)

def crossing (C : Type) (e : Event m) := shift m (symbol C e.letter)

def closureWord (u : Script p p) : List (Token C) :=
  start p ++ (events (code u)).map (crossing C) ++ stop p

theorem closure_sequence (u : Script p p) :
    Sequence (closureWord u) (translate (Braiding.closed u.draw)) := by
  rw [closureWord,translated_closure,
    show crossing C (m:=p.length) = shift p.length ∘ symbol C ∘ Event.letter from rfl,
    ← List.map_map,← List.map_map,events_letters]
  exact (script_sequence u _ rfl).closed

theorem as_closure {u : Script p p} {t : Tangle C .empty .empty}
    (h : Sequence (closureWord u) (translate t)) :
    Quot.mk Isotopic t = Closure.close u.draw :=
  Quot.sound (iso_of_translate (h.determined (closure_sequence u) rfl).eq)

end LeanK6.Divisibility.Tokens
end

