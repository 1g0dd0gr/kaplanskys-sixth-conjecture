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
public import LeanK6.LinkInvariants.GeneralPosition.FramedScan
public import LeanK6.LinkInvariants.GeneralPosition.Reheight

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links

variable {C : Type} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
  {color : V → C} {s t : List V} {k : V → ℤ}
  {es : List (Event V)} {log log' : List (V × Bool)}

theorem label_eq (color : V → C) (h : up σ y = up σ Y) :
    label σ y color = label σ Y color := by
  funext i
  rw [label,label,h]

theorem mpr_heq {A B A' B' : Type} {p : A = B} {q : A' = B'} {a : B} {b : B'}
    (h : HEq a b) : HEq (p.mpr a) (q.mpr b) := by
  subst A
  subst A'
  exact h

theorem Primitive.heq {m : Move V} {p q}
    (a : Primitive σ y color m p) (b : Primitive σ Y color m q) (h : up σ y = up σ Y) :
    HEq p q := by
  cases a <;> cases b
  · unfold drawCup
    apply mpr_heq
    apply mpr_heq
    rw [h]
  · unfold drawCap
    apply mpr_heq
    apply mpr_heq
    rw [h]
  · unfold drawPass
    apply mpr_heq
    apply mpr_heq
    rw [h]
  · rw [label_eq color h]
    rfl
  · rw [label_eq color h]
    rfl

theorem stack_heq {F G : V → Ends C} (lab : F = G) (e : Event V)
    (σ : Equiv.Perm V) (X Y : V → ℝ) (k : V → ℤ)
    {p : Tangle C (block F e.move.src) (block F e.move.tgt)}
    {p' : Tangle C (block G e.move.src) (block G e.move.tgt)}
    {q : Tangle C (row F e.tgt) (row F t)}
    {q' : Tangle C (row G e.tgt) (row G t)}
    (hp : HEq p p') (hq : HEq q q') :
    HEq ((surround F e (adjusted F k e.move p)).stack q)
      ((surround G (reheight σ X Y e) (adjusted G k e.move p')).stack q') := by
  subst G
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rfl

theorem Twisted.heq {p q} (a : Twisted σ x y z color k es s t p log)
    (b : Twisted σ X Y Z color k (es.map (reheight σ X Y)) s t q log')
    (h : up σ y = up σ Y) : HEq p q := by
  induction a generalizing log' with
  | wires =>
    cases b
    rw [label_eq color h]
  | step e _ act _ ih =>
    cases b with
    | step _ _ act' rest' =>
      exact stack_heq (label_eq color h) e σ X Y k (act.heq act' h) (ih rest')

theorem twistLog_reheight (es : List (Event V)) (σ : Equiv.Perm V)
    (X Y : V → ℝ) (k : V → ℤ) : twistLog (es.map (reheight σ X Y)) k = twistLog es k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,twistLog_cons,twistLog_cons,ih]
    rfl

namespace Signs

variable [Finite V] (S : Signs σ x y z X Y Z) (D : InteriorsDisjoint σ x y z)
  (hc : ∀ i, color (σ i) = color i)
include D

theorem corrected_eq (k : V → ℤ) :
    correctedDiagram S.source S.noShort z hc k = correctedDiagram S.target S.noShort Z hc k := by
  obtain ⟨es,T⟩ := scan S.source S.noShort z
  have A := corrected_realizes S.source S.noShort z hc k T
  have B := corrected_realizes S.target S.noShort Z hc k (S.trace D.depth T)
  exact eq_of_heq (A.heq B S.up_eq)

theorem record_eq (k : V → ℤ) :
    correctionRecord S.source S.noShort z hc k = correctionRecord S.target S.noShort Z hc k := by
  obtain ⟨es,T⟩ := scan S.source S.noShort z
  have A := corrected_realizes S.source S.noShort z hc k T
  have B := corrected_realizes S.target S.noShort Z hc k (S.trace D.depth T)
  rw [A.record,B.record,twistLog_reheight]

theorem diagram_eq :
    diagram S.source S.noShort z hc = diagram S.target S.noShort Z hc := by
  simpa only [corrected_zero] using S.corrected_eq D hc 0

theorem framed_eq :
    framedDiagram S.source S.noShort z hc = framedDiagram S.target S.noShort Z hc :=
  congrArg (Quot.mk Isotopic) (S.diagram_eq D hc)

theorem correctedLink_eq (k : V → ℤ) :
    correctedLink S.source S.noShort z hc k = correctedLink S.target S.noShort Z hc k :=
  congrArg (Quot.mk Isotopic) (S.corrected_eq D hc k)

end Signs

end LeanK6.Divisibility.LinkPosition
end

