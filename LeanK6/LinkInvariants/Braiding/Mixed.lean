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

public import LeanK6.LinkInvariants.Braiding.Gate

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

theorem mixed (s : Bool) (i j : C) (w : Row C)
    (f : a ⟶ pos i * neg j * w * b) :
    State (pos i * neg j * w) f ↔
      State (neg j * pos i * w) (b:=b) (f ≫ (cross s (pos i) (neg j) ⊚ 𝟙 (w*b))) := by
  erw [state_pos_sign i s (neg j*w) f, state_neg j w (b:=b*pos i),
    state_neg j (pos i*w) (b:=b), state_pos_sign i s w]
  unfold takePos
  erw [cross_right s (pos i) (neg j) (w*b), ← Category.assoc,
    neg_post j (b:=pos i*(w*b))]

theorem Gate.pos_neg (s : Bool) (i j : C) : Gate (cross s (pos i) (neg j)) := by
  intro w a b f hf
  exact (mixed s i j w f).mp hf

theorem Gate.neg_pos (s : Bool) (i j : C) : Gate (cross s (neg i) (pos j)) := by
  intro w a b f hf
  apply (mixed (!s) j i w _).mpr
  erw [Category.assoc,pad_right,cancel,both_id,Category.comp_id]
  exact hf

theorem rotate_pair (s : Bool) (x y z : Row C) :
    (cross s x y ⊚ 𝟙 z) ≫ cross s y (x*z) ≫ cross s x (z*y) =
      cross s x (y*z) ≫ cross s y (z*x) ≫ (𝟙 z ⊚ cross s x y) := by
  have slide : (𝟙 y ⊚ cross s x z) ≫ (cross s y z ⊚ 𝟙 x) =
      cross s (y*x) z := (cross_left s y x z).symm
  erw [cross_right s y x z,cross_right s x z y,cross_right s x y z,cross_right s y z x]
  simp only [Category.assoc]
  erw [← Category.assoc (𝟙 x ⊚ cross s y z),← cross_left,
    ← Category.assoc (𝟙 y ⊚ cross s x z) (cross s y z ⊚ 𝟙 x),slide,
    ← Category.assoc (cross s y x ⊚ 𝟙 z),natural s (cross s y x) (𝟙 z),Category.assoc]

theorem Gate.pos_pos (s : Bool) (i j : C) : Gate (cross s (pos i) (pos j)) := by
  intro w a b f hf
  have hb := hf.up.2
  have h := (state_pos_sign j s w (b:=b*pos i) _).mp
    ((state_pos_sign i s (pos j*w) f).mp hf)
  have k := h.post ((Traced.braid (.cross s (up_pos i) (up_pos j))).front hb)
  apply (state_pos_sign j s (pos i*w) _).mpr
  apply (state_pos_sign i s w (b:=b*pos j) _).mpr
  unfold takePos at *
  erw [Category.assoc,Category.assoc,rotate_pair]
  erw [← pair_pad,Category.assoc,Category.assoc] at k
  exact k

end LeanK6.Divisibility.Braiding
end
