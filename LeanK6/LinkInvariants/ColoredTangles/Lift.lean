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

public import LeanK6.LinkInvariants.ColoredTangles.Hexagons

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

theorem straighten (π : C → D) (c : D) (o : Bool) :
      Parallel π (leftInv _ ≫ cup c o ⊠ wires (strand c o) ≫ assoc _ _ _ ≫
        wires (strand c o) ⊠ cap c o ≫ right _) (wires (strand c o)) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,p3,l4,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,p2,l3,rfl⟩ := p3.stack_inv
    obtain ⟨_,_,_,p1,l2,rfl⟩ := p2.stack_inv
    obtain ⟨_,_,_,l0,l1,rfl⟩ := p1.stack_inv
    obtain ⟨_,_,e₁,e₂,e₃⟩ := l0.leftInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,k,m,e₁,e₂,e₃⟩ := l1.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,h,e₁,e₂,e₃⟩ := k.cup_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := m.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := l2.assoc_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,r,t,e₁,e₂,e₃⟩ := l3.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := r.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := t.cap_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := l4.right_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.one _ _ _ h),.straighten _ _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q
  rename_i i h
  exact ⟨_,.stack (.stack (.stack (.stack (.leftInv (.one i c o h))
    (.beside (.cup i c o h) (.wires (.one i c o h))))
    (.assoc (.one i c o h) (.one i c (!o) h) (.one i c o h)))
    (.beside (.wires (.one i c o h)) (.cap i c o h))) (.right (.one i c o h)),.symm (.straighten _ _)⟩

theorem straighten' (π : C → D) (c : D) (o : Bool) :
      Parallel π (rightInv _ ≫ wires (strand c !o) ⊠ cup c o ≫ assocInv _ _ _ ≫
        cap c o ⊠ wires (strand c !o) ≫ left _) (wires (strand c !o)) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,p3,l4,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,p2,l3,rfl⟩ := p3.stack_inv
    obtain ⟨_,_,_,p1,l2,rfl⟩ := p2.stack_inv
    obtain ⟨_,_,_,l0,l1,rfl⟩ := p1.stack_inv
    obtain ⟨_,_,e₁,e₂,e₃⟩ := l0.rightInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,m,k,e₁,e₂,e₃⟩ := l1.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,h,e₁,e₂,e₃⟩ := k.cup_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := m.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := l2.assocInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,t,r,e₁,e₂,e₃⟩ := l3.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := r.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := t.cap_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := l4.left_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.one _ _ _ h),.straighten' _ o⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q
  rename_i i h
  exact ⟨_,.stack (.stack (.stack (.stack (.rightInv (.one i c (!o) h))
    (.beside (.wires (.one i c (!o) h)) (.cup i c o h)))
    (.assocInv (.one i c (!o) h) (.one i c o h) (.one i c (!o) h)))
    (.beside (.cap i c o h) (.wires (.one i c (!o) h)))) (.left (.one i c (!o) h)),.symm (.straighten' _ o)⟩

theorem isotopic (π : C → D) {f g : Tangle D a b} (r : Isotopic f g) : Parallel π f g := by
  induction r with
  | refl f =>
    have k : Sends π f f := by intro A B s h; exact ⟨_,h,.refl _⟩
    exact ⟨k,k⟩
  | symm _ i => exact i.symm
  | trans _ _ i j => exact ⟨Sends.trans i.1 j.1,Sends.trans j.2 i.2⟩
  | stack _ _ i j => exact i.stack j
  | beside _ _ i j => exact i.beside j
  | wires_stack f => exact wires_stack π f
  | stack_wires f => exact stack_wires π f
  | stack_assoc f g h => exact stack_assoc π f g h
  | wires_beside a b => exact wires_beside π a b
  | slide f g h k => exact slide π f g h k
  | assoc_natural f g h => exact assoc_natural π f g h
  | assoc_inv a b c => exact assoc_inv π a b c
  | inv_assoc a b c => exact inv_assoc π a b c
  | left_natural f => exact left_natural π f
  | left_inv a => exact left_inv π a
  | inv_left a => exact inv_left π a
  | right_natural f => exact right_natural π f
  | right_inv a => exact right_inv π a
  | inv_right a => exact inv_right π a
  | pentagon a b c d => exact pentagon π a b c d
  | triangle a b => exact triangle π a b
  | over_natural f g => exact over_natural π f g
  | over_under a b => exact over_under π a b
  | under_over a b => exact under_over π a b
  | over_left a b c => exact over_left π a b c
  | over_right a b c => exact over_right π a b c
  | straighten c o => exact straighten π c o
  | straighten' c o => exact straighten' π c o
  | full_turn f => exact turns π f
  | curls c o => exact curls π c o

end LeanK6.Divisibility.Tints
end

