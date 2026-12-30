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

public import LeanK6.LinkInvariants.ColoredTangles.Invert

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tints
open LeanK6.Statements.Links Ends Tangle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxSize 7000
variable {C D : Type} {π : C → D}
    {a b c d x y z u v w : Ends D} {A B E F X Y Z U V W : Ends C}

theorem Label.cupR (p : Label π a A) : Tint π (.cupR a) (.cupR A) := by
  induction p with
  | nil => exact .leftInv .nil
  | one i j o e => exact .cup i j o e
  | pair p q i j =>
    exact .stack (.stack (.stack i (.beside (.stack (.rightInv p) (.beside (.wires p) j))
      (.wires p.turn))) (.beside (.assocInv p q q.turn) (.wires p.turn)))
      (.assoc (.pair p q) q.turn p.turn)

theorem Label.cupL (p : Label π a A) : Tint π (.cupL a) (.cupL A) := by
  induction p with
  | nil => exact .leftInv .nil
  | one i j o e => cases o <;> exact .cup i j _ e
  | pair p q i j =>
    exact .stack (.stack (.stack j (.beside (.stack (.rightInv q.turn) (.beside (.wires q.turn) i))
      (.wires q))) (.beside (.assocInv q.turn p.turn p) (.wires q)))
      (.assoc (.pair q.turn p.turn) p q)

theorem Label.capR (p : Label π a A) : Tint π (.capR a) (.capR A) := by
  induction p with
  | nil => exact .left .nil
  | one i j o e => exact .cap i j o e
  | pair p q i j =>
    exact .stack (.stack (.stack (.assocInv (.pair q.turn p.turn) p q)
      (.beside (.assoc q.turn p.turn p) (.wires q)))
      (.beside (.stack (.beside (.wires q.turn) i) (.right q.turn)) (.wires q))) j

theorem Label.capL (p : Label π a A) : Tint π (.capL a) (.capL A) := by
  induction p with
  | nil => exact .left .nil
  | one i j o e => cases o <;> exact .cap i j _ e
  | pair p q i j =>
    exact .stack (.stack (.stack (.assocInv (.pair p q) q.turn p.turn)
      (.beside (.assoc p q q.turn) (.wires p.turn)))
      (.beside (.stack (.beside (.wires p) j) (.right p)) (.wires p.turn))) i

theorem Tint.cupR_inv {f : Tangle C A B} (p : Tint π (.cupR a) f) :
    ∃ X, Label π a X ∧ A = .empty ∧ B = X.beside X.turn ∧ HEq f (Tangle.cupR X) := by
  induction a generalizing A B with
  | empty =>
    simp only [Tangle.cupR] at p
    cases p with
    | leftInv h => cases h;exact ⟨_,.nil,rfl,rfl,HEq.rfl⟩
  | strand j o =>
    simp only [Tangle.cupR] at p
    cases p with
    | cup i _ _ e => exact ⟨_,.one i j o e,rfl,rfl,HEq.rfl⟩
  | beside a b i j =>
    simp only [Tangle.cupR] at p
    cases p with | stack p l =>
    cases p with | stack p k =>
    cases p with | stack f h =>
    obtain ⟨X,x,rfl,rfl,u⟩ := i f
    cases u
    obtain ⟨_,_,_,_,_,_,h0,r,q,s,t⟩ := h.beside_inv
    cases q; cases s; cases t
    cases h0 with | stack first g =>
    cases g with | beside w g =>
    obtain ⟨Y,y,rfl,rfl,v⟩ := j g
    cases v
    cases w
    cases first
    obtain ⟨_,u,v⟩ := r.wires_inv
    cases u; cases v
    obtain ⟨_,_,_,_,_,_,k0,k',q,s,t⟩ := k.beside_inv
    cases q; cases s; cases t
    obtain ⟨_,_,_,_,_,_,q,s,t⟩ := k0.assocInv_inv
    cases q; cases s; cases t
    obtain ⟨_,u,v⟩ := k'.wires_inv
    cases u; cases v
    obtain ⟨_,_,_,_,_,_,q,s,t⟩ := l.assoc_inv
    cases q; cases s; cases t
    exact ⟨_,.pair x y,rfl,rfl,HEq.rfl⟩

end LeanK6.Divisibility.Tints
end

