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

public import LeanK6.LinkInvariants.ColoredTangles.Bundles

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

theorem Tint.turnR {f : Tangle D a b} {s : Tangle C A B} (p : Tint π f s) :
    Tint π f.turnR s.turnR := by
  obtain ⟨u,v⟩ := p.ends
  exact .stack (.stack (.stack (.stack (.stack (.rightInv v.turn)
      (.beside (.wires v.turn) u.cupR))
      (.beside (.wires v.turn) (.beside p (.wires u.turn))))
      (.assocInv v.turn v u.turn)) (.beside v.capR (.wires u.turn))) (.left u.turn)

theorem Tint.turnR_inv {f : Tangle D a b} {s : Tangle C A B} (p : Tint π f.turnR s) :
    ∃ (X Y : Ends C) (t : Tangle C X Y),
      Tint π f t ∧ A = Y.turn ∧ B = X.turn ∧ HEq s t.turnR := by
  unfold Tangle.turnR at p
  obtain ⟨_,_,_,p4,r,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p3,c2,rfl⟩ := p4.stack_inv
  obtain ⟨_,_,_,p2,mid,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,blk,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,l,c1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := l.rightInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,m1,w1,e₁,e₂,e₃⟩ := c1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := w1.cupR_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m1.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,m2,q,e₁,e₂,e₃⟩ := blk.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,tg,w2,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := mid.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k2,w3,e₁,e₂,e₃⟩ := c2.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := k2.capR_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w3.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := r.left_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,_,_,tg,rfl,rfl,HEq.rfl⟩

theorem Tint.turnL {f : Tangle D a b} {s : Tangle C A B} (p : Tint π f s) :
    Tint π f.turnL s.turnL := by
  obtain ⟨u,v⟩ := p.ends
  exact .stack (.stack (.stack (.stack (.stack (.leftInv v.turn)
      (.beside u.cupL (.wires v.turn)))
      (.beside (.beside (.wires u.turn) p) (.wires v.turn)))
      (.assoc u.turn v v.turn)) (.beside (.wires u.turn) v.capL)) (.right u.turn)

theorem Tint.turnL_inv {f : Tangle D a b} {s : Tangle C A B} (p : Tint π f.turnL s) :
    ∃ (X Y : Ends C) (t : Tangle C X Y),
      Tint π f t ∧ A = Y.turn ∧ B = X.turn ∧ HEq s t.turnL := by
  unfold Tangle.turnL at p
  obtain ⟨_,_,_,p4,r,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p3,c2,rfl⟩ := p4.stack_inv
  obtain ⟨_,_,_,p2,mid,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,blk,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,l,c1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := l.leftInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,w1,m1,e₁,e₂,e₃⟩ := c1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := w1.cupL_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m1.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,q,m2,e₁,e₂,e₃⟩ := blk.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,w2,tg,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := mid.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,w3,k2,e₁,e₂,e₃⟩ := c2.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := k2.capL_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w3.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := r.right_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,_,_,tg,rfl,rfl,HEq.rfl⟩
theorem turns (π : C → D) (f : Tangle D a b) : Parallel π f.turnR f.turnL := by
  constructor
  · intro A B s h
    obtain ⟨_,_,t,v,rfl,rfl,p⟩ := h.turnR_inv
    cases p
    exact ⟨_,v.turnL,.full_turn t⟩
  intro A B s h
  obtain ⟨_,_,t,v,rfl,rfl,p⟩ := h.turnL_inv
  cases p
  exact ⟨_,v.turnR,.symm (.full_turn t)⟩

end LeanK6.Divisibility.Tints
end

