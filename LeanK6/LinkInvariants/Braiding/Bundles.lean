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

public import LeanK6.LinkInvariants.Braiding.Down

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

theorem Gate.elementary (s : Bool) (i j : C) (o p : Bool) :
    Gate (cross s (strand i o) (strand j p)) := by
  cases o <;> cases p
  · exact neg_neg s i j
  · exact neg_pos s i j
  · exact pos_neg s i j
  · exact pos_pos s i j

theorem Gate.single (s : Bool) (i : C) (o : Bool) (y : Row C) :
    Gate (cross s (strand i o) y) := by
  induction y using rows with
  | empty =>
    erw [cross_nil]
    exact wire _
  | cons j p z ih =>
    rw [cross_right]
    exact ((elementary s i j o p).back _).thenDo (ih.front _)

theorem Gate.bundle (s : Bool) (x y : Row C) : Gate (cross s x y) := by
  induction x using rows with
  | empty =>
    erw [nil_cross]
    exact wire _
  | cons i o z ih =>
    rw [cross_left]
    exact (ih.front _).thenDo ((single s i o y).back _)

theorem bend_new (t : C) (f : a ⟶ b) :
    takeNeg t (b:=pos t*b) (f ≫ (cup t false ⊚ 𝟙 b)) = 𝟙 (pos t) ⊚ f := by
  unfold takeNeg
  erw [← pad_left,Category.assoc,← pad_mix,pad_pair (cap t false),pad_right,
    other_snake t false,both_id,Category.comp_id]

theorem Gate.new_pair (t : C) : Gate (cup t false) := by
  intro w a b f hf
  apply (state_neg t (pos t*w) (b:=b) _).mpr
  apply (state_pos t w (b:=b) _).mpr
  unfold takePos
  erw [bend_new t (b:=w*b) f,natural]
  have h : State w (b:=b) f := hf
  exact (h.back (up_pos t)).pre (.braid (.cross true (up_pos t) h.up.1))

theorem Gate.upward (t : C) (o : Bool) : Gate (cup t o) := by
  cases o
  · exact new_pair t
  · have e := ((new_pair t).thenDo ((on_pos (Traced.curl false t)).front (neg t))).thenDo
      (neg_pos false t t)
    erw [cup_twist true t,Category.assoc,cancel true,Category.comp_id] at e
    exact e

theorem restore (t : C) (f : a ⟶ neg t * b) :
    (cup t false ⊚ 𝟙 a) ≫ (𝟙 (neg t) ⊚ takeNeg t f) = f := by
  unfold takeNeg
  erw [← pad_left,← pair_pad,← Category.assoc,interchange, nil_both,
    Category.assoc, pad_pair (cup t false),← pad_mix, pad_right,snake t false,
    both_id,Category.comp_id]

theorem close_pair (t : C) (f : a ⟶ neg t * pos t * b) :
    f ≫ (cap t true ⊚ 𝟙 b) = traceL t (takeNeg t (b:=pos t*b) f) := by
  unfold traceL
  erw [← Category.assoc,restore]

end LeanK6.Divisibility.Braiding
end
