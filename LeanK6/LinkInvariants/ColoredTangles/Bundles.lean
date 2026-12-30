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

public import LeanK6.LinkInvariants.ColoredTangles.Bundle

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

theorem Tint.cupL_inv {f : Tangle C A B} (p : Tint π (.cupL a) f) :
    ∃ X, Label π a X ∧ A = .empty ∧ B = X.turn.beside X ∧ HEq f (Tangle.cupL X) := by
  induction a generalizing A B with
  | empty =>
    simp only [Tangle.cupL] at p
    cases p with
    | leftInv h => cases h; exact ⟨_,.nil,rfl,rfl,HEq.rfl⟩
  | strand j o =>
    cases o <;> simp only [Tangle.cupL] at p <;> cases p with
    | cup i _ _ e => exact ⟨_,.one i j _ e,rfl,rfl,HEq.rfl⟩
  | beside a b i j =>
    simp only [Tangle.cupL] at p
    obtain ⟨_,_,_,p1,a0,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,p2,a1,rfl⟩ := p1.stack_inv
    obtain ⟨_,_,_,pa,a2,rfl⟩ := p2.stack_inv
    obtain ⟨_,y,q,s,t⟩ := j pa
    cases q; cases s; cases t
    obtain ⟨_,_,_,_,_,_,p3,wr,e₁,e₂,e₃⟩ := a2.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,r0,p4,rfl⟩ := p3.stack_inv
    obtain ⟨_,_,_,_,_,_,wl,pb,e₁,e₂,e₃⟩ := p4.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,x,q,s,t⟩ := i pb
    cases q; cases s; cases t
    obtain ⟨_,e₂,e₃⟩ := wl.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r0.rightInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := wr.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,k0,k1,e₁,e₂,e₃⟩ := a1.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := k0.assocInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := k1.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := a0.assoc_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.pair x y,rfl,rfl,HEq.rfl⟩

theorem Tint.capL_inv {f : Tangle C A B} (p : Tint π (.capL a) f) :
    ∃ X, Label π a X ∧ A = X.beside X.turn ∧ B = .empty ∧ HEq f (Tangle.capL X) := by
  induction a generalizing A B with
  | empty =>
    simp only [Tangle.capL] at p
    cases p with
    | left h => cases h; exact ⟨_,.nil,rfl,rfl,HEq.rfl⟩
  | strand j o =>
    cases o <;> simp only [Tangle.capL] at p <;>
      obtain ⟨i,e,rfl,rfl,h⟩ := p.cap_inv <;> cases h
    · exact ⟨_,.one i j false e,rfl,rfl,HEq.rfl⟩
    exact ⟨_,.one i j true e,rfl,rfl,HEq.rfl⟩
  | beside a b i j =>
    simp only [Tangle.capL] at p
    obtain ⟨_,_,_,p1,pa,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,p2,a1,rfl⟩ := p1.stack_inv
    obtain ⟨_,_,_,a0,a2,rfl⟩ := p2.stack_inv
    obtain ⟨_,x,q,s,t⟩ := i pa
    cases q; cases s; cases t
    obtain ⟨_,_,_,_,_,_,p3,wr,e₁,e₂,e₃⟩ := a1.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,p4,r0,rfl⟩ := p3.stack_inv
    obtain ⟨_,_,_,_,_,_,wl,pb,e₁,e₂,e₃⟩ := p4.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,y,q,s,t⟩ := j pb
    cases q; cases s; cases t
    obtain ⟨_,e₂,e₃⟩ := wl.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r0.right_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := wr.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,k0,k1,e₁,e₂,e₃⟩ := a2.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := k0.assoc_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := k1.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := a0.assocInv_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.pair x y,rfl,rfl,HEq.rfl⟩

theorem Tint.capR_inv {f : Tangle C A B} (p : Tint π (.capR a) f) :
    ∃ X, Label π a X ∧ A = X.turn.beside X ∧ B = .empty ∧ HEq f (Tangle.capR X) := by
  induction a generalizing A B with
  | empty =>
    simp only [Tangle.capR] at p
    cases p with
    | left h => cases h; exact ⟨_,.nil,rfl,rfl,HEq.rfl⟩
  | strand j o =>
    simp only [Tangle.capR] at p
    obtain ⟨i,e,rfl,rfl,h⟩ := p.cap_inv
    cases h
    exact ⟨_,.one i j o e,rfl,rfl,HEq.rfl⟩
  | beside a b i j =>
    simp only [Tangle.capR] at p
    obtain ⟨_,_,_,p1,pa,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,p2,a1,rfl⟩ := p1.stack_inv
    obtain ⟨_,_,_,a0,a2,rfl⟩ := p2.stack_inv
    obtain ⟨_,x,q,s,t⟩ := j pa
    cases q; cases s; cases t
    obtain ⟨_,_,_,_,_,_,p3,wr,e₁,e₂,e₃⟩ := a1.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,p4,r0,rfl⟩ := p3.stack_inv
    obtain ⟨_,_,_,_,_,_,wl,pb,e₁,e₂,e₃⟩ := p4.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,y,q,s,t⟩ := i pb
    cases q; cases s; cases t
    obtain ⟨_,e₂,e₃⟩ := wl.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r0.right_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := wr.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,k0,k1,e₁,e₂,e₃⟩ := a2.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := k0.assoc_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := k1.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := a0.assocInv_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.pair y x,rfl,rfl,HEq.rfl⟩
end LeanK6.Divisibility.Tints
end

