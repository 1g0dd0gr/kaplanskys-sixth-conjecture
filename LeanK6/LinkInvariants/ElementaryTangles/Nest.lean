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

public import LeanK6.LinkInvariants.ElementaryTangles.Return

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


variable {n : ℕ} {t : C} {es : List (Token C)} {p : List C}

theorem Sequence.trace {f : pos t * a ⟶ pos t * a} (u : Sequence es f) :
    Sequence ([(0,.create t false)] ++ es.map (shift 1) ++ [(0,.erase)])
      (traceL (a:=a) (b:=a) t f) := by
  rw [traceL,← Category.assoc]
  exact (((Sequence.atom (.birth t false)).right a).append (u.left (neg t))).append
    ((Sequence.atom (.death t true)).right a)

def position (i : Fin n) := n - (i.val+1)

def start (p : List C) : List (Token C) :=
  (List.ofFn fun i => (position i,Mark.create (p.get i) false)).reverse

def stop (p : List C) : List (Token C) :=
  List.ofFn fun i : Fin p.length => (position i,Mark.erase)

@[simp] theorem start_nil : start ([] : List C) = [] := rfl
@[simp] theorem stop_nil : stop ([] : List C) = [] := rfl

theorem start_cons (t : C) (p : List C) :
    start (t::p) = start p ++ [(p.length,.create t false)] := by
  unfold start
  erw [List.ofFn_succ (n:=p.length),List.reverse_cons]
  simp [position]

theorem stop_cons (t : C) (p : List C) :
    stop (t::p) = (p.length,.erase)::stop p := by
  unfold stop
  rw [List.length_cons,List.ofFn_succ]
  simp [position]

theorem Sequence.closed {f : row p ⟶ row p} (u : Sequence es f) :
    Sequence (start p ++ es.map (shift p.length) ++ stop p)
      (traceEnds (a:=1) (b:=1) (upEnds p) f) := by
  induction p generalizing es with
  | nil =>
    erw [trace_empty]
    simpa
  | cons t p ih =>
    rw [close_step,start_cons,stop_cons]
    have m := ih (Sequence.trace (a:=row p) (t:=t) u)
    simpa only [List.map_append,List.map_cons,List.map_nil,List.map_map,shift_comp,
      show ∀ e : Mark C, shift p.length (0,e) = (p.length,e) by intro; rfl,
      List.length_cons,List.append_assoc,List.cons_append,List.nil_append] using m

end LeanK6.Divisibility.Tokens
end

