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

public import LeanK6.LinkInvariants.ColoredTangles.Vertical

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

theorem assoc_inv (π : C → D) (a b c : Ends D) : Parallel π (assoc a b c ≫ assocInv a b c) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,m,n,i,e₁,e₂,e₃⟩ := q.assoc_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r.assocInv_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.pair (.pair m n) i),.assoc_inv _ _ _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair u i =>
  cases u with | pair m n =>
  exact ⟨_,.stack (.assoc m n i) (.assocInv m n i),.symm (.assoc_inv _ _ _)⟩

theorem inv_assoc (π : C → D) (a b c : Ends D) : Parallel π (assocInv a b c ≫ assoc a b c) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,m,n,i,e₁,e₂,e₃⟩ := q.assocInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r.assoc_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.pair m (.pair n i)),.inv_assoc _ _ _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair m u =>
  cases u with | pair n i =>
  exact ⟨_,.stack (.assocInv m n i) (.assoc m n i),.symm (.inv_assoc _ _ _)⟩

theorem left_inv (π : C → D) (a : Ends D) : Parallel π (left a ≫ leftInv a) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,m,e₁,e₂,e₃⟩ := q.left_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r.leftInv_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.pair .nil m),.left_inv _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair u m =>
  cases u
  exact ⟨_,.stack (.left m) (.leftInv m),.symm (.left_inv _)⟩

theorem inv_left (π : C → D) (a : Ends D) : Parallel π (leftInv a ≫ left a) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,m,e₁,e₂,e₃⟩ := q.leftInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r.left_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires m,.inv_left _⟩
  intro A B s p
  obtain ⟨m,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  exact ⟨_,.stack (.leftInv m) (.left m),.symm (.inv_left _)⟩

theorem right_inv (π : C → D) (a : Ends D) : Parallel π (right a ≫ rightInv a) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,m,e₁,e₂,e₃⟩ := q.right_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r.rightInv_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.pair m .nil),.right_inv _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair m u =>
  cases u
  exact ⟨_,.stack (.right m) (.rightInv m),.symm (.right_inv _)⟩

theorem inv_right (π : C → D) (a : Ends D) : Parallel π (rightInv a ≫ right a) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,m,e₁,e₂,e₃⟩ := q.rightInv_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r.right_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires m,.inv_right _⟩
  intro A B s p
  obtain ⟨m,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  exact ⟨_,.stack (.rightInv m) (.right m),.symm (.inv_right _)⟩

theorem over_under (π : C → D) (a b : Ends D) : Parallel π (over a b ≫ under b a) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,m,n,e₁,e₂,e₃⟩ := q.over_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := r.under_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.pair m n),.over_under _ _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair m n =>
  exact ⟨_,.stack (.over m n) (.under n m),.symm (.over_under _ _)⟩

theorem under_over (π : C → D) (a b : Ends D) : Parallel π (under a b ≫ over b a) (wires _) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,m,n,e₁,e₂,e₃⟩ := q.under_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := r.over_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.wires (.pair m n),.under_over _ _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair m n =>
  exact ⟨_,.stack (.under m n) (.over n m),.symm (.under_over _ _)⟩


end LeanK6.Divisibility.Tints
end


