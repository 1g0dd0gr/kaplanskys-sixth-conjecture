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

public import LeanK6.LinkInvariants.ColoredTangles.Curls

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

theorem Label.word (h : Label π a A) (u : List Bool) :
    Tint π (curlWord a u) (curlWord A u) := by
  induction u with
  | nil => exact .wires h
  | cons b u i => cases b
                  · exact .stack h.inverseCurl i
                  · exact .stack h.curlR i

theorem Tint.word_inv {s : Tangle C A B} {u : List Bool} (p : Tint π (curlWord a u) s) :
    Label π a A ∧ B = A ∧ HEq s (curlWord A u) := by
  induction u generalizing B with
  | nil => exact p.wires_inv
  | cons b u i =>
    cases b <;> simp only [curlWord] at p <;> obtain ⟨_,_,_,h,g,rfl⟩ := p.stack_inv
    · obtain ⟨v,rfl,t⟩ := h.inverseCurl_inv
      cases t
      obtain ⟨_,rfl,t⟩ := i g
      cases t
      exact ⟨v,rfl,HEq.rfl⟩
    obtain ⟨v,rfl,t⟩ := h.curlR_inv
    cases t
    obtain ⟨_,rfl,t⟩ := i g
    cases t
    exact ⟨v,rfl,HEq.rfl⟩

theorem curls (π : C → D) (j : D) (o : Bool) :
    Parallel π (.curlR (.strand j o)) (.curlL (.strand j o)) := by
  constructor
  · intro A B s p
    obtain ⟨h,rfl,v⟩ := p.curlR_inv
    cases v
    exact ⟨_,h.curlL,by cases h; exact .curls _ _⟩
  intro A B s p
  obtain ⟨h,rfl,v⟩ := p.curlL_inv
  cases v
  exact ⟨_,h.curlR,by cases h; exact .symm (.curls _ _)⟩

variable {f g h : Tangle D a b}

theorem Sends.trans (u : Sends π f g) (v : Sends π g h) : Sends π f h := by
  intro A B s p
  obtain ⟨t,q,e⟩ := u p
  obtain ⟨l,r,m⟩ := v q
  exact ⟨l,r,.trans e m⟩

theorem Sends.stack {h k : Tangle D b c} (u : Sends π f g) (v : Sends π h k) :
    Sends π (f ≫ h) (g ≫ k) := by
  intro A B s p
  obtain ⟨_,_,_,q,r,rfl⟩ := p.stack_inv
  obtain ⟨_,i,m⟩ := u q
  obtain ⟨_,j,n⟩ := v r
  exact ⟨_,.stack i j,.stack m n⟩

theorem Sends.beside {h k : Tangle D c d} (u : Sends π f g) (v : Sends π h k) :
    Sends π (f ⊠ h) (g ⊠ k) := by
  intro A B s p
  obtain ⟨_,_,_,_,_,_,q,r,rfl,rfl,e⟩ := p.beside_inv
  cases e
  obtain ⟨_,i,m⟩ := u q
  obtain ⟨_,j,n⟩ := v r
  exact ⟨_,.beside i j,.beside m n⟩

theorem Parallel.stack {h k : Tangle D b c} (u : Parallel π f g) (v : Parallel π h k) :
    Parallel π (f ≫ h) (g ≫ k) := ⟨Sends.stack u.1 v.1,Sends.stack u.2 v.2⟩

theorem Parallel.beside {h k : Tangle D c d} (u : Parallel π f g) (v : Parallel π h k) :
    Parallel π (f ⊠ h) (g ⊠ k) := ⟨Sends.beside u.1 v.1,Sends.beside u.2 v.2⟩

end LeanK6.Divisibility.Tints
end

