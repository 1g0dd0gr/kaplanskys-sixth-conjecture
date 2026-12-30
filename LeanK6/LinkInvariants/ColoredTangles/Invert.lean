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

public import LeanK6.LinkInvariants.ColoredTangles.Relation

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

variable {f : Tangle D a b} {g : Tangle D b c} {h : Tangle D c d}
    {s : Tangle C A B}

namespace Tint

theorem stack_inv (p : Tint π (f ≫ g) s) :
    ∃ (X : Ends C) (k : Tangle C A X) (l : Tangle C X B), Tint π f k ∧ Tint π g l ∧ s = (k ≫ l) := by
  cases p with | stack u v => exact ⟨_,_,_,u,v,rfl⟩

theorem beside_inv (p : Tint π (f ⊠ h) s) :
    ∃ (X Y Z W : Ends C) (k : Tangle C X Y) (l : Tangle C Z W),
      Tint π f k ∧ Tint π h l ∧ A = X.beside Z ∧ B = Y.beside W ∧ HEq s (k ⊠ l) := by
  cases p with | beside u v => exact ⟨_,_,_,_,_,_,u,v,rfl,rfl,HEq.rfl⟩

theorem wires_inv (p : Tint π (.wires a) s) :
    Label π a A ∧ B = A ∧ HEq s (Tangle.wires A) := by
  cases p with | wires e => exact ⟨e,rfl,HEq.rfl⟩
end Tint
theorem Tint.assoc_inv {f : Tangle C X Y} (p : Tint π (.assoc a b c) f) :
    ∃ A B E, Label π a A ∧ Label π b B ∧ Label π c E ∧
      X = ((A.beside B).beside E) ∧ Y = (A.beside (B.beside E)) ∧ HEq f (Tangle.assoc A B E) := by
  cases p with | assoc i j k => exact ⟨_,_,_,i,j,k,rfl,rfl,HEq.rfl⟩

theorem Tint.assocInv_inv {f : Tangle C X Y} (p : Tint π (.assocInv a b c) f) :
    ∃ A B E, Label π a A ∧ Label π b B ∧ Label π c E ∧
      X = (A.beside (B.beside E)) ∧ Y = ((A.beside B).beside E) ∧ HEq f (Tangle.assocInv A B E) := by
  cases p with | assocInv i j k => exact ⟨_,_,_,i,j,k,rfl,rfl,HEq.rfl⟩

theorem Tint.rightInv_inv {f : Tangle C X Y} (p : Tint π (.rightInv a) f) :
    ∃ A, Label π a A ∧
      X = A ∧ Y = (A.beside .empty) ∧ HEq f (Tangle.rightInv A) := by
  cases p with | rightInv i => exact ⟨_,i,rfl,rfl,HEq.rfl⟩

theorem Tint.leftInv_inv {f : Tangle C X Y} (p : Tint π (.leftInv a) f) :
    ∃ A, Label π a A ∧
      X = A ∧ Y = (Ends.empty.beside A) ∧ HEq f (Tangle.leftInv A) := by
  cases p with | leftInv i => exact ⟨_,i,rfl,rfl,HEq.rfl⟩

theorem Tint.right_inv {f : Tangle C X Y} (p : Tint π (.right a) f) :
    ∃ A, Label π a A ∧
      X = (A.beside .empty) ∧ Y = A ∧ HEq f (Tangle.right A) := by
  cases p with | right i => exact ⟨_,i,rfl,rfl,HEq.rfl⟩

theorem Tint.left_inv {f : Tangle C X Y} (p : Tint π (.left a) f) :
    ∃ A, Label π a A ∧
      X = (Ends.empty.beside A) ∧ Y = A ∧ HEq f (Tangle.left A) := by
  cases p with | left i => exact ⟨_,i,rfl,rfl,HEq.rfl⟩

theorem Tint.over_inv {f : Tangle C X Y} (p : Tint π (.over a b) f) :
    ∃ A B, Label π a A ∧ Label π b B ∧
      X = (A.beside B) ∧ Y = (B.beside A) ∧ HEq f (Tangle.over A B) := by
  cases p with | over i j => exact ⟨_,_,i,j,rfl,rfl,HEq.rfl⟩

theorem Tint.under_inv {f : Tangle C X Y} (p : Tint π (.under a b) f) :
    ∃ A B, Label π a A ∧ Label π b B ∧
      X = (A.beside B) ∧ Y = (B.beside A) ∧ HEq f (Tangle.under A B) := by
  cases p with | under i j => exact ⟨_,_,i,j,rfl,rfl,HEq.rfl⟩
def capName : ∀ {a b : Ends D}, Tangle D a b → Option (D × Bool)
  | _,_,.cap j o => some (j,o)
  | _,_,_ => none

theorem Tint.extract_cap {g : Tangle D a b} {f : Tangle C A B} {j : D} {o : Bool}
    (p : Tint π g f) (q : capName g = some (j,o)) :
    ∃ i, π i = j ∧ A = (Ends.strand i (!o)).beside (.strand i o) ∧ B = .empty ∧
      HEq f (Tangle.cap i o) := by
  cases p <;> simp only [capName,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at q
  obtain ⟨rfl,rfl⟩ := q
  exact ⟨_,by assumption,rfl,rfl,HEq.rfl⟩

theorem Tint.cap_inv {f : Tangle C A B} {j : D} {o : Bool} (p : Tint π (.cap j o) f) :
    ∃ i, π i = j ∧ A = (Ends.strand i (!o)).beside (.strand i o) ∧ B = .empty ∧
      HEq f (Tangle.cap i o) := p.extract_cap rfl

theorem Tint.cup_inv {f : Tangle C A B} {j : D} {o : Bool} (p : Tint π (.cup j o) f) :
    ∃ i, π i = j ∧ A = .empty ∧ B = (Ends.strand i o).beside (.strand i (!o)) ∧
      HEq f (Tangle.cup i o) := by
  cases p with | cup i _ _ e => exact ⟨i,e,rfl,rfl,HEq.rfl⟩

end LeanK6.Divisibility.Tints
end

