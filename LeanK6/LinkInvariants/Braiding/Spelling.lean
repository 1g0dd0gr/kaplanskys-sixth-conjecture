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

public import LeanK6.LinkInvariants.Braiding.Letters

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c d u v w x y z : Row C}

theorem spell {f : x ⟶ y} (h : Elementary f) :
    ∃ (p q : List C) (u : Script p q), x = row p ∧ y = row q ∧ HEq f u.read := by
  induction h with
  | id hx =>
    obtain ⟨p,rfl⟩ := row_of_up hx
    exact ⟨p,p,.wires p,rfl,rfl,heq_of_eq (Script.read_id p).symm⟩
  | swap s i j hr =>
    obtain ⟨p,rfl⟩ := row_of_up hr
    cases s
    · refine ⟨i::j::p,j::i::p,.negative j i p,rfl,rfl,?_⟩
      exact heq_of_eq (Script.read_negative _ _ _).symm
    · refine ⟨i::j::p,j::i::p,.positive i j p,rfl,rfl,?_⟩
      exact heq_of_eq (Script.read_positive _ _ _).symm
  | next i _ ih =>
    obtain ⟨p,q,u,rfl,rfl,h⟩ := ih
    rw [eq_of_heq h]
    exact ⟨i::p,i::q,.push i u,rfl,rfl,heq_of_eq (Script.read_push i u).symm⟩
  | stack _ _ ih ik =>
    obtain ⟨p,q,u,rfl,rfl,e⟩ := ih
    obtain ⟨r,s,v,hqr,rfl,k⟩ := ik
    obtain rfl := row_injective hqr
    rw [eq_of_heq e,eq_of_heq k]
    exact ⟨p,s,.cat u v,rfl,rfl,heq_of_eq (Script.read_cat u v).symm⟩

theorem braid_script {p q : List C} {f : row p ⟶ row q} (h : Braid f) :
    ∃ u : Script p q, u.read = f := by
  obtain ⟨l,r,d,hp,hq,e⟩ := spell h.elementary
  obtain rfl := row_injective hp
  obtain rfl := row_injective hq
  exact ⟨d,(eq_of_heq e).symm⟩

end LeanK6.Divisibility.Braiding
end
