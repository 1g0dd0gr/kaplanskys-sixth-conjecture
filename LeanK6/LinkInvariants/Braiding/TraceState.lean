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

public import LeanK6.LinkInvariants.Braiding.State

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

theorem neg_trace (t i : C) (f : a*pos t ⟶ neg i * b * pos t) :
    takeNeg i (b:=b) (traceR t f) =
      traceR (a:=pos i * a) (b:=b) t (takeNeg i (b:=b * pos t) f) := by
  unfold takeNeg
  erw [trace_pad,trace_after, pad_pair (cap i false)]

theorem pos_trace (t i : C) (f : a*pos t ⟶ pos i * b * pos t) :
    takePos true i (b:=b) (traceR t f) =
      traceR (a:=a) (b:=b * pos i) t (takePos true i (b:=b * pos t) f ≫
        (𝟙 b ⊚ cross false (pos t) (pos i))) := by
  unfold takePos
  erw [trace_after, cross_right true (pos i) b (pos t), Category.assoc, Category.assoc,
    pad_left,cancel true,both_id,Category.comp_id]

theorem State.close (t : C) {f : a*pos t ⟶ w*(b*pos t)} (hf : State w f) :
    State w (traceR (a:=a) (b:=w*b) t f) := by
  induction w using rows generalizing a b with
  | empty => exact (state_one _).mpr (.close t ((state_one _).mp hf))
  | cons i o w ih =>
    cases o
    · apply (state_neg i w _).mpr
      erw [neg_trace t i (b:=w*b)]
      exact ih ((state_neg i w f).mp hf)
    · apply (state_pos i w _).mpr
      erw [pos_trace t i (b:=w*b),pair_pad w b]
      exact ih (((state_pos i w f).mp hf).post
        ((Traced.braid (.cross false (up_pos t) (up_pos i))).front (up_mul.mp hf.up.2).1))

end LeanK6.Divisibility.Braiding
end
