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

public import LeanK6.LinkInvariants.ColoredTangles.Turn
public import LeanK6.LinkInvariants.GeneralPosition.Curls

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

open Framing LinkPosition

theorem Label.curlR (u : Label π a A) : Tint π (Tangle.curlR a) (Tangle.curlR A) :=
  .stack (.stack (.stack (.stack (.stack (.stack (.rightInv u)
    (.beside (.wires u) u.cupR)) (.assocInv u u u.turn))
    (.beside (.over u u) (.wires u.turn))) (.assoc u u u.turn))
    (.beside (.wires u) u.capL)) (.right u)

theorem Tint.curlR_inv {s : Tangle C A B} (p : Tint π (Tangle.curlR a) s) :
    Label π a A ∧ B = A ∧ HEq s (Tangle.curlR A) := by
  have k := p.ends.1
  unfold Tangle.curlR at p
  obtain ⟨_,_,_,p5,e6,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p4,e5,rfl⟩ := p5.stack_inv
  obtain ⟨_,_,_,p3,e4,rfl⟩ := p4.stack_inv
  obtain ⟨_,_,_,p2,e3,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,e2,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,e0,e1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := e0.rightInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,m1,w1,e₁,e₂,e₃⟩ := e1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := w1.cupR_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m1.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := e2.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k0,m2,e₁,e₂,e₃⟩ := e3.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := k0.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := e4.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,w3,k2,e₁,e₂,e₃⟩ := e5.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w3.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := e6.right_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e,u,v⟩ := k2.capL_inv
  obtain ⟨w,z⟩ := Ends.beside.inj e
  cases w
  cases turn_inj z
  cases u; cases v
  exact ⟨k,rfl,HEq.rfl⟩

theorem Label.curlL (u : Label π a A) : Tint π (Tangle.curlL a) (Tangle.curlL A) :=
  .stack (.stack (.stack (.stack (.stack (.stack (.leftInv u)
    (.beside u.cupL (.wires u))) (.assoc u.turn u u))
    (.beside (.wires u.turn) (.over u u))) (.assocInv u.turn u u))
    (.beside u.capR (.wires u))) (.left u)

theorem Tint.curlL_inv {s : Tangle C A B} (p : Tint π (Tangle.curlL a) s) :
    Label π a A ∧ B = A ∧ HEq s (Tangle.curlL A) := by
  have k := p.ends.1
  unfold Tangle.curlL at p
  obtain ⟨_,_,_,p5,e6,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p4,e5,rfl⟩ := p5.stack_inv
  obtain ⟨_,_,_,p3,e4,rfl⟩ := p4.stack_inv
  obtain ⟨_,_,_,p2,e3,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,e2,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,e0,e1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := e0.leftInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,w1,m1,e₁,e₂,e₃⟩ := e1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := w1.cupL_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m1.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := e2.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,m2,k0,e₁,e₂,e₃⟩ := e3.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := k0.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := e4.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k2,w3,e₁,e₂,e₃⟩ := e5.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w3.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := e6.left_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e,u,v⟩ := k2.capR_inv
  obtain ⟨w,z⟩ := Ends.beside.inj e
  cases z
  cases turn_inj w
  cases u; cases v
  exact ⟨k,rfl,HEq.rfl⟩

theorem Label.inverseCurl (u : Label π a A) : Tint π (inverseCurl a) (inverseCurl A) :=
  .stack (.stack (.stack (.stack (.stack (.stack (.rightInv u)
    (.beside (.wires u) u.cupR)) (.assocInv u u u.turn))
    (.beside (.under u u) (.wires u.turn))) (.assoc u u u.turn))
    (.beside (.wires u) u.capL)) (.right u)

theorem Tint.inverseCurl_inv {s : Tangle C A B} (p : Tint π (inverseCurl a) s) :
    Label π a A ∧ B = A ∧ HEq s (inverseCurl A) := by
  have k := p.ends.1
  unfold inverseCurl at p
  obtain ⟨_,_,_,p5,e6,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p4,e5,rfl⟩ := p5.stack_inv
  obtain ⟨_,_,_,p3,e4,rfl⟩ := p4.stack_inv
  obtain ⟨_,_,_,p2,e3,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,e2,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,e0,e1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := e0.rightInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,m1,w1,e₁,e₂,e₃⟩ := e1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := w1.cupR_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m1.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := e2.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k0,m2,e₁,e₂,e₃⟩ := e3.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := k0.under_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := m2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := e4.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,w3,k2,e₁,e₂,e₃⟩ := e5.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := w3.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := e6.right_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e,u,v⟩ := k2.capL_inv
  obtain ⟨w,z⟩ := Ends.beside.inj e
  cases w
  cases turn_inj z
  cases u; cases v
  exact ⟨k,rfl,HEq.rfl⟩
end LeanK6.Divisibility.Tints
end

