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
public import LeanK6.LinkInvariants.HeightOrdering.Pieces
public import LeanK6.LinkInvariants.GeneralPosition.Stability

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

open LinkPosition (Move Event Primitive Runs Twisted Realizes row block label surround adjusted)

variable {V : Type*} {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {k depth : V → ℤ}
  {es fs : List (Event V)} {s t : List V} {log : List (V × Bool)}

open LinkPosition (up label_eq)

variable {Y : V → ℝ}

theorem reorient_primitive {m : Move V} {p}
    (a : Primitive σ y color m p) (h : up σ y = up σ Y) :
    ∃ q, Primitive σ Y color m q := by
  cases a with
  | cup v i j inc hc ho => exact ⟨_,.cup v i j inc hc (by rwa [← h])⟩
  | cap v i j inc hc ho => exact ⟨_,.cap v i j inc hc (by rwa [← h])⟩
  | straight v i j inc hc ho => exact ⟨_,.straight v i j inc hc (by rwa [← h])⟩
  | over i j => exact ⟨_,.over i j⟩
  | under i j => exact ⟨_,.under i j⟩

theorem Picture.reorient {p} (a : Picture σ y color k es s t p) (h : up σ y = up σ Y) :
    ∃ q, Picture σ Y color k es s t q ∧ HEq p q := by
  induction a with
  | wires s =>
    refine ⟨_,.wires _,?_⟩
    rw [label_eq color h]
  | step e act _ ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    obtain ⟨r,hr⟩ := reorient_primitive act h
    refine ⟨_,.step e hr hq,?_⟩
    exact LinkPosition.stack_heq (label_eq color h) e σ Y Y k (act.heq hr h) hq'

theorem Picture.reorient_closed {p} (a : Picture σ y color k es [] [] p)
    (h : up σ y = up σ Y) : Picture σ Y color k es [] [] p := by
  obtain ⟨q,hq,he⟩ := a.reorient h
  have e : (p : Tangle C .empty .empty) = q := eq_of_heq he
  cases e
  exact hq

theorem Picture.match_reoriented {u v : List V} {p q} (a : Picture σ y color k es s t p)
    (b : Picture σ Y color k fs u v q) (h : up σ y = up σ Y) (he : es = fs)
    (hs : s = u) (ht : t = v) : Matches (translate p) (translate q) := by
  obtain ⟨p',a',ha⟩ := a.reorient h
  refine Matches.trans ?_ (a'.match_of_same b he hs ht)
  have e : ∀ (F G : V → Ends C) (p : Tangle C (row F s) (row F t))
      (q : Tangle C (row G s) (row G t)), F = G → HEq p q → Matches (translate p) (translate q) := by
    rintro F _ p' q' rfl eq
    rw [eq_of_heq eq]
  exact e _ _ _ _ (label_eq color h) ha

end LeanK6.Divisibility.Layering
end

