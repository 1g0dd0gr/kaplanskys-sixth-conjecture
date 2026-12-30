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

public import LeanK6.LinkInvariants.Braiding.Crossing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

open MonoidalCategory

def arrange : (a : Ends C) → Frame (flatten a) a
  | .empty => Frame.empty
  | .strand t o => Frame.atom t o
  | .beside a b => (arrange a).product (arrange b)

theorem flatten_obj (x : Row C) : flatten (obj x) = x := by
  induction x using rows with
  | empty => rfl
  | cons c o x ih =>
    change strand c o * flatten (obj x) = _
    rw [ih]

def cup (t : C) (o : Bool) : (1 : Row C) ⟶ strand t o * strand t (!o) :=
  Frame.empty.bring ((Frame.atom t o).product (Frame.atom t (!o))) (depict (.cup t o))

def cap (t : C) (o : Bool) : strand t (!o) * strand t o ⟶ (1 : Row C) :=
  ((Frame.atom t (!o)).product (Frame.atom t o)).bring Frame.empty (depict (.cap t o))

def translate {a b : Ends C} (t : Tangle C a b) : flatten a ⟶ flatten b :=
  (arrange a).bring (arrange b) (depict t)

section Translation
variable {a b c d : Ends C}
theorem translate_eq {f g : Tangle C a b} (h : Isotopic f g) :
    translate f = translate g :=
  congrArg ((arrange a).bring (arrange b)) ((depicted f g).mpr h)

theorem wires (a : Ends C) : translate (.wires a) = 𝟙 (flatten a) :=
  Frame.bring_id (arrange a)

theorem stack (f : Tangle C a b) (g : Tangle C b c) :
    translate (.stack f g) = translate f ≫ translate g :=
  Frame.bring_comp (arrange a) (arrange b) (arrange c) (depict f) (depict g)

theorem beside (f : Tangle C a b) (g : Tangle C c d) :
    translate (.beside f g) = translate f ⊚ translate g :=
  Frame.bring_both (arrange a) (arrange b) (arrange c) (arrange d) (depict f) (depict g)

theorem assoc (a b c : Ends C) : translate (.assoc a b c) = 𝟙 (flatten a * flatten b * flatten c) :=
  Frame.bring_assoc (arrange a) (arrange b) (arrange c)

theorem assocInv (a b c : Ends C) :
    translate (.assocInv a b c) = 𝟙 (flatten a * (flatten b * flatten c)) :=
  Frame.bring_inverse (α_ a b c) (Frame.bring_assoc (arrange a) (arrange b) (arrange c))

theorem left (a : Ends C) : translate (.left a) = 𝟙 (flatten a) :=
  Frame.bring_left (arrange a)

theorem leftInv (a : Ends C) : translate (.leftInv a) = 𝟙 (flatten a) :=
  Frame.bring_inverse (λ_ a) (Frame.bring_left (arrange a))

theorem right (a : Ends C) : translate (.right a) = 𝟙 (flatten a) :=
  Frame.bring_right (arrange a)

theorem rightInv (a : Ends C) : translate (.rightInv a) = 𝟙 (flatten a) :=
  Frame.bring_inverse (ρ_ a) (Frame.bring_right (arrange a))

theorem positive (a b : Ends C) :
    translate (.over a b) = cross true (flatten a) (flatten b) :=
  Frame.bring_swap (arrange a) (arrange b) true

theorem negative (a b : Ends C) :
    translate (.under a b) = cross false (flatten a) (flatten b) :=
  Frame.bring_swap (arrange a) (arrange b) false

theorem creation (t : C) (o : Bool) : translate (.cup t o) = cup t o := rfl

theorem contraction (t : C) (o : Bool) : translate (.cap t o) = cap t o := rfl

end Translation

theorem translate_closed (t : Tangle C .empty .empty) : run (translate t) = depict t := by
  change 𝟙 (Ends.empty) ≫ depict t ≫ 𝟙 _ = depict t
  simp

end LeanK6.Divisibility.Braiding
end
