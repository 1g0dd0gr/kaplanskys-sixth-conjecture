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

public import LeanK6.LinkInvariants.Braiding.Mixed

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

def pairCap (i j : C) : pos i * pos j * neg j * neg i ⟶ (1 : Row C) :=
  (𝟙 (pos i) ⊚ cap j false ⊚ 𝟙 (neg i)) ≫ cap i false

theorem cap_pair_cross (s : Bool) (i j : C) :
    (𝟙 (pos i*pos j) ⊚ cross s (neg i) (neg j)) ≫ pairCap i j =
      (cross s (pos i) (pos j) ⊚ 𝟙 (neg i*neg j)) ≫ pairCap j i := by
  unfold pairCap
  erw [pair_pad,pad_left_assoc,bend_e s (neg i) j false,← pad_left,Category.assoc,
    ← pair_pad,← gather]
  erw [← pad_mix,pad_pair (cap i false),← Category.assoc,pad_right,bend_e (!s) (pos j) i false,Bool.not_not,
    ← pad_right, Category.assoc,← pad_pair,pad_mix]
  rfl

theorem two_neg (i j : C) (f : a ⟶ neg i * neg j * b) :
    takeNeg j (b:=b) (takeNeg i (b:=neg j*b) f) =
      (𝟙 (pos j * pos i) ⊚ f) ≫ (pairCap j i ⊚ 𝟙 b) := by
  unfold takeNeg pairCap
  erw [← pad_left,← pair_pad,Category.assoc,← pad_right,pad_mix,pad_pair]

theorem two_neg_cross (s : Bool) (i j : C) (f : a ⟶ neg i * neg j * b) :
    takeNeg i (b:=b) (takeNeg j (b:=neg i*b) (f ≫ (cross s (neg i) (neg j) ⊚ 𝟙 b))) =
      (cross s (pos i) (pos j) ⊚ 𝟙 a) ≫ takeNeg j (b:=b) (takeNeg i (b:=neg j*b) f) := by
  erw [two_neg,two_neg,← pad_left,Category.assoc,← pad_mix,pad_right,cap_pair_cross,
    ← pad_right,interchange_assoc,pad_pair (cross s _ _) _ b]

theorem Gate.neg_neg (s : Bool) (i j : C) : Gate (cross s (neg i) (neg j)) := by
  intro w a b f hf
  have h := (state_neg j w (b:=b) _).mp ((state_neg i (neg j*w) f).mp hf)
  apply (state_neg j (neg i*w) _).mpr
  apply (state_neg i w (b:=b) _).mpr
  erw [two_neg_cross s i j (b:=w*b)]
  exact h.pre (.braid ((Braid.cross s (up_pos i) (up_pos j)).pair (.wire hf.up.1)))

end LeanK6.Divisibility.Braiding
end
