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

public import LeanK6.LinkInvariants.ColoredTangles.Following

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

open LinkPosition
variable {I : Type} {σ : Equiv.Perm I} {ξ η ζ : I → ℝ} {col : I → D}
  {k : I → ℤ} {es : List (Event I)} {e : Event I} {m : Move I}
  {f : I → Ends D} {g h : I → Ends C} {l r t : List I}
  {α β γ : I → C}

theorem decoration_backward (π : C → D) (f : I → Ends D) (k : I → ℤ) (m : Move I) :
    Backward π (decorate f k m).wires := by
  cases m with
  | birth => exact Backward.beside (Backward.word _ _ _) (Backward.word _ _ _)
  | pass => exact Backward.word _ _ _
  | death | cross => exact Backward.wires _ _

theorem decoration_tint (u : ∀ i, Label π (f i) (g i)) (k : I → ℤ) (m : Move I) :
    Tint π (decorate f k m).wires (decorate g k m).wires := by
  cases m with
  | birth => exact .beside ((u _).word _) ((u _).word _)
  | pass => exact (u _).word _
  | death | cross => exact .wires (Labels.onBlock (fun i _ => u i))

theorem decoration_ends {p : Tangle C A B} (u : Tint π (decorate f k m).wires p) :
    B = A := by
  cases m with
  | birth =>
    obtain ⟨_,_,_,_,_,_,i,j,rfl,rfl,_⟩ := u.beside_inv
    rw [i.word_inv.2.1,j.word_inv.2.1]
  | pass => exact u.word_inv.2.1
  | death | cross => exact u.wires_inv.2.1

theorem adjusted_fixed {p : Tangle D (block f m.src) (block f m.tgt)}
    (u : Fixed π p) (k : I → ℤ) : Fixed π (adjusted f k m p) := by
  unfold adjusted
  split
  · exact u
  exact Fixed.final u (decoration_backward _ _ _ _)

theorem adjusted_tint {p : Tangle D (block f m.src) (block f m.tgt)}
    {q : Tangle C (block g m.src) (block g m.tgt)} (v : Tint π p q)
    (u : ∀ i, Label π (f i) (g i)) (k : I → ℤ) :
    Tint π (adjusted f k m p) (adjusted g k m q) := by
  unfold adjusted
  rw [decorate_log,decorate_log]
  split
  · exact v
  exact .stack v (decoration_tint u k m)

theorem adjusted_inv {p : Tangle D (block f m.src) (block f m.tgt)}
    (u : Inner (f:=f) (s:=m.src) (t:=m.tgt) π g h (adjusted f k m p)) :
    Inner (f:=f) (s:=m.src) (t:=m.tgt) π g h p := by
  unfold adjusted at u
  split at u
  · exact u
  obtain ⟨_,w⟩ := u
  obtain ⟨_,_,_,i,j,_⟩ := w.stack_inv
  obtain rfl := decoration_ends j
  exact ⟨_,i⟩

theorem event_tint {p q} (v : ∀ i, π (α i) = col i)
    (u : Primitive σ η col e.move p) (w : Primitive σ η α e.move q) (k : I → ℤ) :
    Tint π (surround (label σ η col) e (adjusted (label σ η col) k e.move p))
      (surround (label σ η α) e (adjusted (label σ η α) k e.move q)) := by
  have l (i) : Label π (label σ η col i) (label σ η α i) := .one _ _ _ (v i)
  exact Tint.wrap (adjusted_tint (primitive_tint v u w) l k) l

theorem event_fixed {p} (π : C → D) (u : Primitive σ η col e.move p) (k : I → ℤ) :
    Fixed π (surround (label σ η col) e (adjusted (label σ η col) k e.move p)) :=
  Fixed.wrap (adjusted_fixed (primitive_fixed π u) k)

end LeanK6.Divisibility.Tints
end

