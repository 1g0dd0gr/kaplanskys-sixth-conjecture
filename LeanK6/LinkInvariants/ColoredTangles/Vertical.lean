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

public import LeanK6.LinkInvariants.ColoredTangles.Together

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

theorem wires_stack (π : C → D) {a b : Ends D} (f : Tangle D a b) : Parallel π (wires a ≫ f) f := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,e₂,e₃⟩ := q.wires_inv
    cases e₂; cases e₃
    exact ⟨_,r,.wires_stack _⟩
  intro A B s p
  exact ⟨_,.stack (.wires p.ends.1) p,.symm (.wires_stack _)⟩

theorem stack_wires (π : C → D) {a b : Ends D} (f : Tangle D a b) : Parallel π (f ≫ wires b) f := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,e₂,e₃⟩ := r.wires_inv
    cases e₂; cases e₃
    exact ⟨_,q,.stack_wires _⟩
  intro A B s p
  exact ⟨_,.stack p (.wires p.ends.2),.symm (.stack_wires _)⟩

theorem stack_assoc (π : C → D) {a b c d : Ends D} (f : Tangle D a b) (g : Tangle D b c) (h : Tangle D c d) :
      Parallel π (f ≫ g ≫ h) (f ≫ (g ≫ h)) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,i,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,m,n,rfl⟩ := q.stack_inv
    exact ⟨_,.stack m (.stack n i),.stack_assoc _ _ _⟩
  intro A B s p
  obtain ⟨_,_,_,m,q,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,n,i,rfl⟩ := q.stack_inv
  exact ⟨_,.stack (.stack m n) i,.symm (.stack_assoc _ _ _)⟩

theorem wires_beside (π : C → D) (a b : Ends D) : Parallel π (wires a ⊠ wires b) (wires (a.beside b)) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,_,_,_,q,r,e₁,e₂,e₃⟩ := p.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨m,e₂,e₃⟩ := q.wires_inv
    cases e₂; cases e₃
    obtain ⟨n,e₂,e₃⟩ := r.wires_inv
    cases e₂; cases e₃
    exact ⟨_,.wires (.pair m n),.wires_beside _ _⟩
  intro A B s p
  obtain ⟨q,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  cases q with | pair m n =>
  exact ⟨_,.beside (.wires m) (.wires n),.symm (.wires_beside _ _)⟩

theorem slide (π : C → D) {a b c x y z : Ends D} (f : Tangle D a b) (g : Tangle D b c) (h : Tangle D x y)
      (k : Tangle D y z) : Parallel π ((f ≫ g) ⊠ (h ≫ k)) (f ⊠ h ≫ g ⊠ k) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,_,_,_,q,r,e₁,e₂,e₃⟩ := p.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,m,n,rfl⟩ := q.stack_inv
    obtain ⟨_,_,_,i,j,rfl⟩ := r.stack_inv
    exact ⟨_,.stack (.beside m i) (.beside n j),.slide _ _ _ _⟩
  intro A B s p
  obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,_,_,_,m,i,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,n,j,e₁,e₂,e₃⟩ := r.beside_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.beside (.stack m n) (.stack i j),.symm (.slide _ _ _ _)⟩

theorem assoc_natural (π : C → D) {a b c x y z : Ends D} (f : Tangle D a x) (g : Tangle D b y) (h : Tangle D c z) :
      Parallel π ((f ⊠ g) ⊠ h ≫ assoc x y z) (assoc a b c ≫ f ⊠ (g ⊠ h)) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,_,_,_,w,i,e₁,e₂,e₃⟩ := q.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,m,n,e₁,e₂,e₃⟩ := w.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r.assoc_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.stack (.assoc m.ends.1 n.ends.1 i.ends.1) (.beside m (.beside n i)),.assoc_natural _ _ _⟩
  intro A B s p
  obtain ⟨_,_,_,r,q,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,_,_,_,m,w,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,n,i,e₁,e₂,e₃⟩ := w.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r.assoc_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.stack (.beside (.beside m n) i) (.assoc m.ends.2 n.ends.2 i.ends.2),.symm (.assoc_natural _ _ _)⟩

theorem left_natural (π : C → D) {a b : Ends D} (f : Tangle D a b) : Parallel π (wires empty ⊠ f ≫ left b) (left a ≫ f) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,_,_,_,w,m,e₁,e₂,e₃⟩ := q.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := w.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r.left_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.stack (.left m.ends.1) m,.left_natural _⟩
  intro A B s p
  obtain ⟨_,_,_,q,m,rfl⟩ := p.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := q.left_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.stack (.beside (.wires .nil) m) (.left m.ends.2),.symm (.left_natural _)⟩

theorem right_natural (π : C → D) {a b : Ends D} (f : Tangle D a b) :
      Parallel π (f ⊠ wires empty ≫ right b) (right a ≫ f) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,_,_,_,m,w,e₁,e₂,e₃⟩ := q.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := w.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := r.right_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.stack (.right m.ends.1) m,.right_natural _⟩
  intro A B s p
  obtain ⟨_,_,_,q,m,rfl⟩ := p.stack_inv
  obtain ⟨_,_,e₁,e₂,e₃⟩ := q.right_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.stack (.beside m (.wires .nil)) (.right m.ends.2),.symm (.right_natural _)⟩

theorem over_natural (π : C → D) {a b x y : Ends D} (f : Tangle D a x) (g : Tangle D b y) :
      Parallel π (f ⊠ g ≫ over x y) (over a b ≫ g ⊠ f) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,_,_,_,m,n,e₁,e₂,e₃⟩ := q.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := r.over_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.stack (.over m.ends.1 n.ends.1) (.beside n m),.over_natural _ _⟩
  intro A B s p
  obtain ⟨_,_,_,r,q,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,_,_,_,n,m,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := r.over_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.stack (.beside m n) (.over m.ends.2 n.ends.2),.symm (.over_natural _ _)⟩


end LeanK6.Divisibility.Tints
end

