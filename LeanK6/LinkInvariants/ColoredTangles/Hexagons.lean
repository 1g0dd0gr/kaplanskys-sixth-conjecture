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

public import LeanK6.LinkInvariants.ColoredTangles.Cancel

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

theorem pentagon (π : C → D) (a b c d : Ends D) :
      Parallel π (assoc (a.beside b) c d ≫ assoc a b (c.beside d))
        (assoc a b c ⊠ wires d ≫ assoc a (b.beside c) d ≫ wires a ⊠ assoc b c d) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,_,i,j,e₁,e₂,e₃⟩ := q.assoc_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,m,n,_,e₁,e₂,e₃⟩ := r.assoc_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.stack (.stack (.beside (.assoc m n i) (.wires j))
      (.assoc m (.pair n i) j)) (.beside (.wires m) (.assoc n i j)),.pentagon _ _ _ _⟩
  intro A B s p
  obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,v,w,rfl⟩ := q.stack_inv
  obtain ⟨_,_,_,_,_,_,v1,v2,e₁,e₂,e₃⟩ := v.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,m,n,i,e₁,e₂,e₃⟩ := v1.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨j,e₂,e₃⟩ := v2.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := w.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,r1,r2,e₁,e₂,e₃⟩ := r.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := r1.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r2.assoc_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.stack (.assoc (.pair m n) i j) (.assoc m n (.pair i j)),.symm (.pentagon _ _ _ _)⟩

theorem triangle (π : C → D) (a b : Ends D) :
      Parallel π (assoc a empty b ≫ wires a ⊠ left b) (right a ⊠ wires b) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
    obtain ⟨_,_,_,m,_,n,e₁,e₂,e₃⟩ := q.assoc_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,_,_,_,_,_,i,j,e₁,e₂,e₃⟩ := r.beside_inv
    cases e₁; cases e₂; cases e₃
    obtain ⟨_,e₂,e₃⟩ := i.wires_inv
    cases e₂; cases e₃
    obtain ⟨_,_,e₁,e₂,e₃⟩ := j.left_inv
    cases e₁; cases e₂; cases e₃
    exact ⟨_,.beside (.right m) (.wires n),.triangle _ _⟩
  intro A B s p
  obtain ⟨_,_,_,_,_,_,q,r,e₁,e₂,e₃⟩ := p.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,m,e₁,e₂,e₃⟩ := q.right_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨n,e₂,e₃⟩ := r.wires_inv
  cases e₂; cases e₃
  exact ⟨_,.stack (.assoc m .nil n) (.beside (.wires m) (.left n)),.symm (.triangle _ _)⟩

theorem over_left (π : C → D) (a b c : Ends D) :
      Parallel π (over (a.beside b) c)
        (assoc a b c ≫ wires a ⊠ over b c ≫ assocInv a c b ≫ over a c ⊠ wires b ≫ assoc c a b) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,q,i,e₁,e₂,e₃⟩ := p.over_inv
    cases e₁; cases e₂; cases e₃
    cases q with | pair m n =>
    exact ⟨_,.stack (.stack (.stack (.stack (.assoc m n i) (.beside (.wires m)
      (.over n i))) (.assocInv m i n)) (.beside (.over m i) (.wires n))) (.assoc i m n),.over_left _ _ _⟩
  intro A B s p
  obtain ⟨_,_,_,p3,r,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p2,q,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,f2,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,f0,f1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,_,m,n,i,e₁,e₂,e₃⟩ := f0.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,g,h,e₁,e₂,e₃⟩ := f1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := g.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := h.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := f2.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,u,v,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := u.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := v.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r.assoc_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.over (.pair m n) i,.symm (.over_left _ _ _)⟩

theorem over_right (π : C → D) (a b c : Ends D) :
      Parallel π (over a (b.beside c))
        (assocInv a b c ≫ over a b ⊠ wires c ≫ assoc b a c ≫ wires b ⊠ over a c ≫ assocInv b c a) := by
  constructor
  · intro A B s p
    obtain ⟨_,_,m,q,e₁,e₂,e₃⟩ := p.over_inv
    cases e₁; cases e₂; cases e₃
    cases q with | pair n i =>
    exact ⟨_,.stack (.stack (.stack (.stack (.assocInv m n i) (.beside (.over m n)
      (.wires i))) (.assoc n m i)) (.beside (.wires n) (.over m i))) (.assocInv n i m),.over_right _ _ _⟩
  intro A B s p
  obtain ⟨_,_,_,p3,r,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,p2,q,rfl⟩ := p3.stack_inv
  obtain ⟨_,_,_,p1,f2,rfl⟩ := p2.stack_inv
  obtain ⟨_,_,_,f0,f1,rfl⟩ := p1.stack_inv
  obtain ⟨_,_,_,m,n,i,e₁,e₂,e₃⟩ := f0.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,g,h,e₁,e₂,e₃⟩ := f1.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := g.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := h.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := f2.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,u,v,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := u.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := v.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := r.assocInv_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨_,.over m (.pair n i),.symm (.over_right _ _ _)⟩


end LeanK6.Divisibility.Tints
end

