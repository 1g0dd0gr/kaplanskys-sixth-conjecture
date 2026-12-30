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

public import LeanK6.LinkInvariants.Braiding.Diagram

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

inductive Label (π : C → D) : Ends D → Ends C → Prop
  | nil : Label π .empty .empty
  | one (i : C) (j : D) (o : Bool) (h : π i = j) : Label π (.strand j o) (.strand i o)
  | pair {a b : Ends D} {A B : Ends C} : Label π a A → Label π b B →
      Label π (a.beside b) (A.beside B)

theorem Label.turn (f : Label π a A) : Label π a.turn A.turn := by
  induction f with
  | nil => exact .nil
  | one i j o h => exact .one i j (!o) h
  | pair _ _ i j => exact .pair j i

theorem turn_turn (a : Ends C) : a.turn.turn = a := by induction a <;> simp_all [Ends.turn]

theorem turn_inj {a b : Ends C} (h : a.turn = b.turn) : a = b := by
  simpa only [turn_turn] using congrArg Ends.turn h

inductive Tint (π : C → D) :
    ∀ {a b : Ends D} {A B : Ends C}, Tangle D a b → Tangle C A B → Prop
  | wires {a : Ends D} {A : Ends C} (p : Label π a A) : Tint π (.wires a) (.wires A)
  | stack {a b c : Ends D} {A B E : Ends C} {f : Tangle D a b} {g : Tangle D b c}
      {s : Tangle C A B} {t : Tangle C B E} :
      Tint π f s → Tint π g t → Tint π (f ≫ g) (s ≫ t)
  | beside {a b c d : Ends D} {A B E F : Ends C} {f : Tangle D a b} {g : Tangle D c d}
      {s : Tangle C A B} {t : Tangle C E F} :
      Tint π f s → Tint π g t → Tint π (f ⊠ g) (s ⊠ t)
  | assoc {a b c : Ends D} {A B E : Ends C} :
      Label π a A → Label π b B → Label π c E → Tint π (.assoc a b c) (.assoc A B E)
  | assocInv {a b c : Ends D} {A B E : Ends C} :
      Label π a A → Label π b B → Label π c E → Tint π (.assocInv a b c) (.assocInv A B E)
  | left {a : Ends D} {A : Ends C} : Label π a A → Tint π (.left a) (.left A)
  | leftInv {a : Ends D} {A : Ends C} : Label π a A → Tint π (.leftInv a) (.leftInv A)
  | right {a : Ends D} {A : Ends C} : Label π a A → Tint π (.right a) (.right A)
  | rightInv {a : Ends D} {A : Ends C} : Label π a A → Tint π (.rightInv a) (.rightInv A)
  | over {a b : Ends D} {A B : Ends C} :
      Label π a A → Label π b B → Tint π (.over a b) (.over A B)
  | under {a b : Ends D} {A B : Ends C} :
      Label π a A → Label π b B → Tint π (.under a b) (.under A B)
  | cup (i : C) (j : D) (o : Bool) (h : π i = j) : Tint π (.cup j o) (.cup i o)
  | cap (i : C) (j : D) (o : Bool) (h : π i = j) : Tint π (.cap j o) (.cap i o)

theorem Tint.ends {f : Tangle D a b} {s : Tangle C A B} (r : Tint π f s) :
    Label π a A ∧ Label π b B := by
  induction r with
  | wires p => exact ⟨p,p⟩
  | stack _ _ i j => exact ⟨i.1,j.2⟩
  | beside _ _ i j => exact ⟨.pair i.1 j.1,.pair i.2 j.2⟩
  | assoc p q r => exact ⟨.pair (.pair p q) r,.pair p (.pair q r)⟩
  | assocInv p q r => exact ⟨.pair p (.pair q r),.pair (.pair p q) r⟩
  | left p => exact ⟨.pair .nil p,p⟩
  | leftInv p => exact ⟨p,.pair .nil p⟩
  | right p => exact ⟨.pair p .nil,p⟩
  | rightInv p => exact ⟨p,.pair p .nil⟩
  | over p q | under p q => exact ⟨.pair p q,.pair q p⟩
  | cup i j o h => exact ⟨.nil,.pair (.one i j o h) (.one i j (!o) h)⟩
  | cap i j o h => exact ⟨.pair (.one i j (!o) h) (.one i j o h),.nil⟩

def Sends (π : C → D) (f g : Tangle D a b) : Prop :=
  ∀ {A B : Ends C} {s : Tangle C A B}, Tint π f s →
    ∃ t : Tangle C A B, Tint π g t ∧ Isotopic s t

def Parallel (π : C → D) (f g : Tangle D a b) : Prop := Sends π f g ∧ Sends π g f

end LeanK6.Divisibility.Tints
end

