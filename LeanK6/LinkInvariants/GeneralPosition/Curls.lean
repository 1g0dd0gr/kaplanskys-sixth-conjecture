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
public import LeanK6.LinkInvariants.GeneralPosition.Correction
public import LeanK6.LinkInvariants.GeneralPosition.Realization
public import LeanK6.LinkInvariants.Framing.Forget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links LeanK6.Divisibility.Framing

variable {C : Type} {a b : Ends C}

def curlWord (a : Ends C) : List Bool → Tangle C a a
  | [] => .wires a
  | true :: l => .stack (.curlR a) (curlWord a l)
  | false :: l => .stack (inverseCurl a) (curlWord a l)

theorem curlWord_same (c : C) (o : Bool) (l : List Bool) :
    Same (curlWord (.strand c o) l) (.wires _) := by
  induction l with
  | nil => exact .framed (.refl _)
  | cons u l ih =>
    cases u
    · exact .trans (.stack (.negative c o) ih) (.framed (.stack_wires _))
    · exact .trans (.stack (.positive c o) ih) (.framed (.stack_wires _))

structure Decoration (F : V → Ends C) (m : Move V) where
  wires : Tangle C (block F m.tgt) (block F m.tgt)
  log : List (V × Bool)

def decorate (F : V → Ends C) (k : V → ℤ) : (m : Move V) → Decoration F m
  | .birth _ i j =>
    ⟨.beside (curlWord (F i) (curlSigns (k i))) (curlWord (F j) (curlSigns (k j))),
      edgeLog k i ++ edgeLog k j⟩
  | .pass _ _ j => ⟨curlWord (F j) (curlSigns (k j)),edgeLog k j⟩
  | .death .. | .cross .. => ⟨.wires _,[]⟩

theorem decorate_log (F : V → Ends C) (k : V → ℤ) (m : Move V) :
    (decorate F k m).log = m.introduced.flatMap (edgeLog k) := by
  cases m <;> simp [decorate,Move.introduced]

def adjusted (F : V → Ends C) (k : V → ℤ) (m : Move V)
    (p : Tangle C (block F m.src) (block F m.tgt)) :
    Tangle C (block F m.src) (block F m.tgt) :=
  if (decorate F k m).log.isEmpty then p else p.stack (decorate F k m).wires

theorem adjusted_zero (F : V → Ends C) (m : Move V)
    (p : Tangle C (block F m.src) (block F m.tgt)) : adjusted F 0 m p = p := by
  cases m <;> simp [adjusted,decorate,edgeLog]

theorem decorate_same (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (k : V → ℤ) (m : Move V) :
    Same (decorate (label σ y color) k m).wires (.wires _) := by
  cases m with
  | birth _ i j =>
    exact .trans (.beside (curlWord_same (color i) (up σ y i) _)
      (curlWord_same (color j) (up σ y j) _)) (.framed (.wires_beside _ _))
  | pass _ _ j => exact curlWord_same (color j) (up σ y j) _
  | death | cross => exact .framed (.refl _)

theorem adjusted_same (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (k : V → ℤ) (m : Move V)
    (p : Tangle C (block (label σ y color) m.src) (block (label σ y color) m.tgt)) :
    Same (adjusted (label σ y color) k m p) p := by
  unfold adjusted
  split
  · exact .framed (.refl _)
  · exact .trans (.stack (.framed (.refl _)) (decorate_same σ y color k m))
      (.framed (.stack_wires _))

theorem besideLeft_same (F : V → Ends C) {s t : List V}
    {p q : Tangle C (row F s) (row F t)} (h : Same p q) (left : List V) :
    Same (besideLeft F p left) (besideLeft F q left) := by
  induction left with
  | nil => exact h
  | cons _ _ ih => exact .beside (.framed (.refl _)) ih

theorem rebracket_same {a' b' : Ends C} (ha : a = a') (hb : b = b')
    {p q : Tangle C a' b'} (h : Same p q)
    (e : Tangle C a b = Tangle C a' b) (f : Tangle C a' b = Tangle C a' b') :
    Same (e.mpr (f.mpr p)) (e.mpr (f.mpr q)) := by
  subst a'
  subst b'
  exact h

theorem surround_same (F : V → Ends C) (e : Event V)
    {p q : Tangle C (block F e.move.src) (block F e.move.tgt)} (h : Same p q) :
    Same (surround F e p) (surround F e q) := by
  have h' := besideLeft_same F
    (Same.stack (.framed (.refl (separate F e.right e.move.src)))
      (.stack (.beside h (.framed (.refl (.wires (row F e.right)))))
        (.framed (.refl (combine F e.right e.move.tgt))))) e.left
  exact rebracket_same (congrArg (row F) (List.append_assoc e.left e.move.src e.right))
    (congrArg (row F) (List.append_assoc e.left e.move.tgt e.right)) h'
    (by rw [List.append_assoc]) (by rw [List.append_assoc])

end LeanK6.Divisibility.LinkPosition
end

