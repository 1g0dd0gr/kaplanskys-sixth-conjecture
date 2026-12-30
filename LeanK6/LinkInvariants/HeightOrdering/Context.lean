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
public import LeanK6.LinkInvariants.HeightOrdering.Moves
public import LeanK6.LinkInvariants.HeightOrdering.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event row block separate combine besideLeft surround)

variable {V : Type*} {a b c d : Row C}

def context (l : Row C) (f : a ⟶ b) (r : Row C) := 𝟙 l ⊚ f ⊚ 𝟙 r

theorem Matches.context {f : a ⟶ b} {g : c ⟶ d} {l l' r r' : Row C}
    (h : Matches f g) (hl : l = l') (hr : r = r') :
    Matches (Layering.context l f r) (Layering.context l' g r') :=
  (Matches.id hl).pair (h.pair (Matches.id hr))

theorem context_id (l a r : Row C) : context l (𝟙 a) r = 𝟙 (l*a*r) := by
  rw [context, both_id, both_id]
  rfl

theorem translate_mpr {a b c d : Ends C} (p : Tangle C c d) (ha : a = c) (hb : b = d) :
    Matches (translate ((congrArg₂ (Tangle C) ha hb).mpr p)) (translate p) := by
  subst c d
  rfl

variable (F : V → Ends C)

theorem translate_separate (s r : List V) :
    Matches (translate (separate F r s)) (𝟙 (flatten (block F s) * flatten (row F r))) := by
  induction s with
  | nil => exact .of_eq (Braiding.leftInv _)
  | cons i s ih =>
    cases s with
    | nil => exact .of_eq (Braiding.wires _)
    | cons j s =>
      rw [LinkPosition.separate, Braiding.stack, Braiding.beside, Braiding.wires, Braiding.assocInv]
      exact ((Matches.refl (𝟙 (flatten (F i)))).both_id ih).comp_id (Matches.refl _)

theorem translate_combine (s r : List V) :
    Matches (translate (combine F r s)) (𝟙 (flatten (block F s) * flatten (row F r))) := by
  induction s with
  | nil => exact .of_eq (Braiding.left _)
  | cons i s ih =>
    cases s with
    | nil => exact .of_eq (Braiding.wires _)
    | cons j s =>
      rw [combine, Braiding.stack, Braiding.beside, Braiding.wires, Braiding.assoc]
      exact (Matches.refl _).id_comp ((Matches.refl (𝟙 (flatten (F i)))).both_id ih)

theorem translate_left {s t : List V} (p : Tangle C (row F s) (row F t)) (l : List V) :
    Matches (translate (besideLeft F p l)) (𝟙 (flatten (row F l)) ⊚ translate p) := by
  induction l with
  | nil => exact .of_eq (nil_both _).symm
  | cons i l ih =>
    rw [besideLeft, Braiding.beside, Braiding.wires]
    refine ((Matches.refl (𝟙 (flatten (F i)))).pair ih).trans (.of_eq ?_)
    rw [← both_assoc, both_id]
    rfl

theorem translate_surround (e : Event V)
    (p : Tangle C (block F e.move.src) (block F e.move.tgt)) :
    Matches (translate (surround F e p))
      (context (flatten (row F e.left)) (translate p) (flatten (row F e.right))) := by
  unfold surround
  refine (translate_mpr _ (congrArg (row F) (List.append_assoc _ _ _)) rfl).trans ?_
  refine (translate_mpr _ rfl (congrArg (row F) (List.append_assoc _ _ _))).trans ?_
  refine (translate_left F _ _).trans ((Matches.refl _).pair ?_)
  rw [Braiding.stack, Braiding.stack, Braiding.beside, Braiding.wires]
  exact (translate_separate F _ _).id_comp
    ((Matches.refl _).comp_id (translate_combine F _ _))

end LeanK6.Divisibility.Layering
end

