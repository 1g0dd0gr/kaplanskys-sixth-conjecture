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
public import LeanK6.LinkInvariants.HeightOrdering.Reorient
public import LeanK6.LinkInvariants.HeightOrdering.Simultaneous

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

variable {e : Event V} {u v : List V}

def Isolated (depth : V → ℤ) (e : Event V) : Prop :=
  match e.move with
  | .birth _ i _ | .death _ i _ | .pass _ i _ =>
    ∀ j, j ∈ e.left ∨ j ∈ e.right → depth j ≠ depth i
  | .cross i j _ => depth i ≠ depth j

def vertexMoves (es : List (Event V)) : List (Move V) :=
  (es.filter fun e => e.move.vertex.isSome).map Event.move

def bare (m : Move V) : Event V := ⟨0, [], [], m⟩

theorem Isolated.selected_vertex (h : Isolated depth e) (d : ℤ)
    (hs : selected depth (only d) e.move = true) :
    e.move.vertex.isSome = true ∧ ∀ i, i ∈ e.left ∨ i ∈ e.right → depth i ≠ d := by
  unfold Isolated at h
  cases k : e.move with
  | cross i j s =>
    rw [k] at h hs
    simp only [selected, only, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact (h (hs.1.trans hs.2.symm)).elim
  | birth | death | pass =>
    rw [k] at h hs
    simp only [selected, only, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨rfl, hs.1 ▸ h⟩

theorem restrict_empty {d : ℤ} (hs : ∀ i ∈ s, depth i ≠ d) :
    restrict depth (only d) s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have h := List.mem_filter.mp hi
  exact hs i h.1 (of_decide_eq_true h.2)

theorem Isolated.cut (h : Isolated depth e) (d : ℤ)
    (hs : selected depth (only d) e.move = true) :
    { Layering.cut depth (only d) e with height := 0 } = bare e.move := by
  have he := (h.selected_vertex d hs).2
  have hl := restrict_empty (s := e.left) (fun i hi => he i (.inl hi))
  have hr := restrict_empty (s := e.right) (fun i hi => he i (.inr hi))
  simp only [Layering.cut, hl, hr, bare]

theorem script_isolated (d : ℤ) (h : ∀ e ∈ es, Isolated depth e) :
    script (restrictEvents depth (only d) es) =
      ((vertexMoves es).filter (selected depth (only d))).map bare := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have hk := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have eq : vertexMoves (e :: es) =
        if e.move.vertex.isSome then e.move :: vertexMoves es else vertexMoves es := by
      cases he : e.move.vertex.isSome <;> simp [vertexMoves, he]
    rw [eq, restrictEvents_cons]
    cases hs : selected depth (only d) e.move with
    | true =>
      rw [(he.selected_vertex d hs).1, ite_eq_left rfl, ite_eq_left rfl,
        List.filter_cons_of_pos hs, List.map_cons]
      exact congrArg₂ List.cons (he.cut d hs) hk
    | false =>
      cases e.move.vertex.isSome
      · exact hk
      · rw [ite_eq_left rfl, List.filter_cons_of_neg (by simp [hs])]
        exact hk

theorem Picture.shuffle_isolated {p q a b} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs u v q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (ha : Swaps σ y color depth s u a) (hb : Swaps σ y color depth t v b)
    (hs : ∀ e ∈ es, Isolated depth e) (hs' : ∀ e ∈ fs, Isolated depth e)
    (hv : vertexMoves es = vertexMoves fs) :
    Isotopic (.stack p b) (.stack a q) := by
  apply h.shuffle_script h' hd hd' ha hb
  intro d
  rw [script_isolated d hs, script_isolated d hs', hv]

theorem Picture.compare_isolated {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k fs s t q)
    (hd : ∀ e ∈ es, Respects depth e.move) (hd' : ∀ e ∈ fs, Respects depth e.move)
    (hs : ∀ e ∈ es, Isolated depth e) (hs' : ∀ e ∈ fs, Isolated depth e)
    (hv : vertexMoves es = vertexMoves fs) : Isotopic p q := by
  apply h.compare_script h' hd hd'
  intro d
  rw [script_isolated d hs, script_isolated d hs', hv]

end LeanK6.Divisibility.Layering
end

