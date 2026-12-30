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

def Forward (π : C → D) (f : Tangle D a b) : Prop :=
  ∀ {A B E : Ends C} {s : Tangle C A B} {t : Tangle C A E},
    Tint π f s → Tint π f t → B = E ∧ HEq s t

def Backward (π : C → D) (f : Tangle D a b) : Prop :=
  ∀ {A B E : Ends C} {s : Tangle C A B} {t : Tangle C E B},
    Tint π f s → Tint π f t → A = E ∧ HEq s t

def Fixed (π : C → D) (f : Tangle D a b) : Prop :=
  ∀ {A B : Ends C} {s t : Tangle C A B}, Tint π f s → Tint π f t → s = t

variable {f : Tangle D a b} {g : Tangle D b c} {h : Tangle D c d}

theorem Fixed.beside (u : Fixed π f) (v : Fixed π h) : Fixed π (f ⊠ h) := by
  intro A B s t p q
  obtain ⟨_,_,_,_,_,_,i,j,e₁,e₂,e₃⟩ := p.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k,l,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  rw [u i k,v j l]

theorem Forward.stack (u : Forward π f) (v : Forward π g) : Forward π (f ≫ g) := by
  intro A B E s t p q
  obtain ⟨_,_,_,i,j,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,k,l,rfl⟩ := q.stack_inv
  obtain ⟨rfl,e⟩ := u i k
  cases e
  obtain ⟨rfl,e⟩ := v j l
  cases e
  exact ⟨rfl,HEq.rfl⟩

theorem Backward.stack (u : Backward π f) (v : Backward π g) : Backward π (f ≫ g) := by
  intro A B E s t p q
  obtain ⟨_,_,_,i,j,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,k,l,rfl⟩ := q.stack_inv
  obtain ⟨rfl,e⟩ := v j l
  cases e
  obtain ⟨rfl,e⟩ := u i k
  cases e
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.beside (u : Forward π f) (v : Forward π h) : Forward π (f ⊠ h) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,_,_,i,j,e₁,e₂,e₃⟩ := p.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k,l,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨rfl,e⟩ := u i k
  cases e
  obtain ⟨rfl,e⟩ := v j l
  cases e
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.wires (π : C → D) (a : Ends D) : Forward π (.wires a) := by
  intro A B E s t p q
  obtain ⟨_,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := q.wires_inv
  cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Forward.fixed (u : Forward π f) : Fixed π f :=
  fun p q => eq_of_heq (u p q).2

theorem Backward.beside (u : Backward π f) (v : Backward π h) : Backward π (f ⊠ h) := by
  intro A B E s t p q
  obtain ⟨_,_,_,_,_,_,i,j,e₁,e₂,e₃⟩ := p.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨_,_,_,_,_,_,k,l,e₁,e₂,e₃⟩ := q.beside_inv
  cases e₁; cases e₂; cases e₃
  obtain ⟨rfl,e⟩ := u i k
  cases e
  obtain ⟨rfl,e⟩ := v j l
  cases e
  exact ⟨rfl,HEq.rfl⟩

theorem Backward.wires (π : C → D) (a : Ends D) : Backward π (.wires a) := by
  intro A B E s t p q
  obtain ⟨_,e₂,e₃⟩ := p.wires_inv
  cases e₂; cases e₃
  obtain ⟨_,e₂,e₃⟩ := q.wires_inv
  cases e₂; cases e₃
  exact ⟨rfl,HEq.rfl⟩

theorem Backward.fixed (u : Backward π f) : Fixed π f :=
  fun p q => eq_of_heq (u p q).2

theorem Fixed.initial (u : Forward π f) (v : Fixed π g) : Fixed π (f ≫ g) := by
  intro A B s t p q
  obtain ⟨_,_,_,i,j,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,k,l,rfl⟩ := q.stack_inv
  obtain ⟨rfl,e⟩ := u i k
  cases e
  rw [v j l]

theorem Fixed.final (u : Fixed π f) (v : Backward π g) : Fixed π (f ≫ g) := by
  intro A B s t p q
  obtain ⟨_,_,_,i,j,rfl⟩ := p.stack_inv
  obtain ⟨_,_,_,k,l,rfl⟩ := q.stack_inv
  obtain ⟨rfl,e⟩ := v j l
  cases e
  rw [u i k]

end LeanK6.Divisibility.Tints
end

