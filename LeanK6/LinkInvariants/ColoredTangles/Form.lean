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

public import LeanK6.LinkInvariants.ColoredTangles.Fixed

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

theorem Forward.assocInv (π : C → D) (a b c : Ends D) : Forward π (.assocInv a b c) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := p.assocInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := q.assocInv_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.leftInv (π : C → D) (a : Ends D) : Forward π (.leftInv a) := by
  intro A B E s t p q
  obtain ⟨_,_,e₁,e₂,e₃⟩ := p.leftInv_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := q.leftInv_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Backward.assoc (π : C → D) (a b c : Ends D) : Backward π (.assoc a b c) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := p.assoc_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,e₁,e₂,e₃⟩ := q.assoc_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Backward.left (π : C → D) (a : Ends D) : Backward π (.left a) := by
  intro A B E s t p q
  obtain ⟨_,_,e₁,e₂,e₃⟩ := p.left_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := q.left_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.over (π : C → D) (a b : Ends D) : Forward π (.over a b) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := p.over_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := q.over_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.under (π : C → D) (a b : Ends D) : Forward π (.under a b) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := p.under_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := q.under_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Backward.cup (π : C → D) (c : D) (o : Bool) : Backward π (.cup c o) := by
  intro A B E s t p q
  obtain ⟨_,_,e₁,e₂,e₃⟩ := p.cup_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := q.cup_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.cap (π : C → D) (c : D) (o : Bool) : Forward π (.cap c o) := by
  intro A B E s t p q
  obtain ⟨_,_,e₁,e₂,e₃⟩ := p.cap_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,e₁,e₂,e₃⟩ := q.cap_inv
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

open LinkPosition

theorem Backward.word (π : C → D) (a : Ends D) (w : List Bool) :
    Backward π (curlWord a w) := by
  intro A B E s t p q
  obtain ⟨_,rfl,e⟩ := p.word_inv
  cases e
  obtain ⟨_,rfl,e⟩ := q.word_inv
  cases e
  exact ⟨rfl,HEq.rfl⟩

end LeanK6.Divisibility.Tints
end

