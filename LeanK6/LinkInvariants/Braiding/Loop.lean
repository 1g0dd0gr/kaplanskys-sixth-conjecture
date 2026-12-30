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

public import LeanK6.LinkInvariants.Braiding.TraceState
public import LeanK6.LinkInvariants.Braiding.TraceMove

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

theorem feed (s : Bool) (x : Row C) (g : a ⟶ b*x) :
    cross s a x ≫ cross s x a ≫ (g ⊚ 𝟙 x) ≫ (𝟙 b ⊚ cross (!s) x x) =
      (g ⊚ 𝟙 x) ≫ (𝟙 b ⊚ cross s x x) ≫ ((cross s b x ≫ cross s x b) ⊚ 𝟙 x) := by
  erw [← Category.assoc (cross s x a),← natural, cross_right s x b x,
    Category.assoc (𝟙 x ⊚ g), Category.assoc (cross s x b ⊚ 𝟙 x),pad_left,cancel,
    both_id,Category.comp_id,← Category.assoc,← natural, cross_left s b x x,
    Category.assoc,Category.assoc,pad_right]

theorem feed_trace (s : Bool) (t : C) (g : a ⟶ b * pos t) :
    traceR (a:=a) (b:=b * pos t) t (cross s a (pos t) ≫ cross s (pos t) a ≫
      (g ⊚ 𝟙 (pos t)) ≫ (𝟙 b ⊚ cross (!s) (pos t) (pos t))) =
    g ≫ (𝟙 b ⊚ twist s t) ≫ cross s b (pos t) ≫ cross s (pos t) b := by
  rw [feed]
  unfold twist
  erw [← trace_before,← trace_after,trace_pad]
  rfl

theorem State.around (s : Bool) (t : C) {g : a ⟶ w*(b*pos t)} (hg : State w g) :
    State w (b:=b*pos t) (g ≫ cross s (w*b) (pos t) ≫ cross s (pos t) (w*b)) := by
  have ha := hg.up.1
  have hb := (up_mul.mp hg.up.2).1
  have h := (((hg.back (up_pos t)).post
    ((Traced.braid (.cross (!s) (up_pos t) (up_pos t))).front hb)).pre
      (Traced.braid (.cross s (up_pos t) ha))).pre (Traced.braid (.cross s ha (up_pos t)))
  have k := (State.close (b:=b*pos t) t h).post ((Traced.curl (!s) t).front hb)
  erw [← pair_pad w b,← pair_pad w b,feed_trace s t (b:=w*b),Category.assoc,
    Category.assoc,Category.assoc,← natural,← Category.assoc (cross s (w*b) _),
    ← natural,← Category.assoc _ _ (cross s _ _), Category.assoc,← Category.assoc (𝟙 (w*b) ⊚ _),
    pad_left_assoc,twist_cancel,both_id,Category.id_comp] at k
  exact k

theorem State.switch (t : C) (s : Bool) {f : a ⟶ pos t*w*b}
    (h : State w (b:=b*pos t) (takePos s t (b:=w*b) f)) :
    State w (b:=b*pos t) (takePos (!s) t (b:=w*b) f) := by
  have k := State.around (b:=b) (!s) t h
  unfold takePos at *
  erw [Category.assoc,cancel_assoc] at k
  exact k

theorem state_pos_sign (t : C) (s : Bool) (w : Row C) (f : a ⟶ pos t*w*b) :
    State (pos t*w) f ↔ State w (b:=b*pos t) (takePos s t (b:=w*b) f) := by
  cases s
  · rw [state_pos]
    exact ⟨State.switch t true, State.switch t false⟩
  · exact state_pos t w f

end LeanK6.Divisibility.Braiding
end
