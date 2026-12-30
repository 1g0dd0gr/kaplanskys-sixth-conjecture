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
public import LeanK6.LinkInvariants.HeightOrdering.Lift
public import LeanK6.LinkInvariants.HeightOrdering.Aligned
public import LeanK6.LinkInvariants.HeightOrdering.Clear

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

inductive Swaps (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (depth : V → ℤ) :
    (s t : List V) → Tangle C (row (label σ y color) s) (row (label σ y color) t) → Prop where
  | wires (s : List V) : Swaps σ y color depth s s (.wires _)
  | single (e : Event V) {p} (action : Primitive σ y color e.move p)
      (active : Exchange depth e.move) :
      Swaps σ y color depth e.src e.tgt (surround (label σ y color) e p)
  | stack {s t u : List V} {p q} (h : Swaps σ y color depth s t p)
      (k : Swaps σ y color depth t u q) : Swaps σ y color depth s u (.stack p q)
  | congr {s t : List V} {p q} (h : Swaps σ y color depth s t p) (e : Isotopic p q) :
      Swaps σ y color depth s t q

namespace Swaps

theorem aligned {p} (h : Swaps σ y color depth s t p) : Aligned depth s t := by
  induction h with
  | wires => exact .refl _
  | single _ _ he => exact he.aligned
  | stack _ _ ih ik => exact ih.trans ik
  | congr _ _ ih => exact ih

theorem layered {p} (h : Swaps σ y color depth s t p) :
    ∃ D : Diagram (port σ y color depth s) (port σ y color depth t),
      Matches D.full (translate p) ∧ D.Clear := by
  induction h with
  | wires s =>
    refine ⟨.wires _, ?_, .wires _⟩
    rw [Braiding.wires]
    exact Matches.id (rowPort_full _ _ _)
  | single e hp he =>
    obtain ⟨D,hD⟩ := liftPrimitive 0 hp he.respects
    simp only [LinkPosition.adjusted_zero] at hD
    refine ⟨Diagram.around (label σ y color) depth e D, ?_, ?_⟩
    · exact Diagram.full_around _ _ _ ((hD allDepths).on (selected_all depth e.move))
    · intro i
      exact (Diagram.eval_erased _ _ _ e ((hD (only i)).off (he.dropped i))).id_target
  | stack _ _ ih ik =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨E,hE,he⟩ := ik
    refine ⟨.stack D E,?_,hd.stack he⟩
    rw [Braiding.stack]
    exact hD.stack hE
  | congr _ e ih =>
    rw [← translate_eq e]
    exact ih

theorem unique {p q} (h : Swaps σ y color depth s t p) (k : Swaps σ y color depth s t q) :
    Isotopic p q := by
  obtain ⟨D,hD,hd⟩ := h.layered
  obtain ⟨E,hE,he⟩ := k.layered
  exact iso_of_translate ((hD.cast hE).mp (hd.unique he))

theorem closed {p} (h : Swaps σ y color depth s s p) : Isotopic p (.wires _) :=
  h.unique (.wires _)

theorem undo {p q} (h : Swaps σ y color depth s t p) (k : Swaps σ y color depth t s q) :
    Isotopic (.stack p q) (.wires _) := (h.stack k).closed

theorem exchange (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (l r : List V) (i j : V) (ne : depth i ≠ depth j) :
    ∃ p, Swaps σ y color depth (l ++ i :: j :: r) (l ++ j :: i :: r) p := by
  let e : Event V := ⟨0,l,r,.cross i j (decide (depth i > depth j))⟩
  have he : Exchange depth e.move := ⟨ne,by simp⟩
  have hp : ∃ p, Primitive σ y color e.move p := by
    dsimp only [e]
    cases decide (depth i > depth j)
    · exact ⟨_,.under i j⟩
    · exact ⟨_,.over i j⟩
  obtain ⟨p,hp⟩ := hp
  have h : ∃ p, Swaps σ y color depth e.src e.tgt p := ⟨_,.single e hp he⟩
  have hs : e.src = l ++ i :: j :: r := List.append_assoc l [i,j] r
  have ht : e.tgt = l ++ j :: i :: r := List.append_assoc l [j,i] r
  rw [hs, ht] at h
  exact h

theorem of_picture {p} (h : Picture σ y color k es s t p)
    (he : ∀ e ∈ es, Exchange depth e.move) : Swaps σ y color depth s t p := by
  induction h with
  | wires => exact .wires _
  | step e hp _ ih =>
    have hx := he e (List.mem_cons_self ..)
    refine stack ?_ (ih (fun a ha => he a (List.mem_cons_of_mem _ ha)))
    have trivial_adjust (m : Move V) (p : Tangle C (block (label σ y color) m.src)
        (block (label σ y color) m.tgt)) (hm : Exchange depth m) :
        adjusted (label σ y color) k m p = p := by
      cases m with
      | cross => rfl
      | _ => contradiction
    rw [trivial_adjust _ _ hx]
    exact .single e hp hx

end Swaps

theorem Adjacent.swaps (h : Adjacent depth s t) (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) :
    ∃ p, Swaps σ y color depth s t p := by
  induction h with
  | refl => exact ⟨_,.wires _⟩
  | swap l r i j ne => exact Swaps.exchange σ y color l r i j ne
  | trans _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨_,hp.stack hq⟩

theorem Aligned.swaps (h : Aligned depth s t) (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) :
    ∃ p, Swaps σ y color depth s t p :=
  h.adjacent.swaps σ y color

theorem Swaps.inverse {p} (h : Swaps σ y color depth s t p) :
    ∃ q, Swaps σ y color depth t s q ∧
      Isotopic (.stack p q) (.wires _) ∧ Isotopic (.stack q p) (.wires _) := by
  obtain ⟨q,hq⟩ := h.aligned.symm.swaps σ y color
  exact ⟨q,hq,h.undo hq,hq.undo h⟩

end LeanK6.Divisibility.Layering
end

