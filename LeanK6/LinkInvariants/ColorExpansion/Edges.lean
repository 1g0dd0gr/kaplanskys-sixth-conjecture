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

public import LeanK6.LinkInvariants.ColorExpansion.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ColorExpansion
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open Tints LinkPosition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {C D V : Type} {π : C → D}
    {a b c d e : Ends D} {A B E F X Y Z : Ends C}

variable {σ : Equiv.Perm V} {ξ η ζ : V → ℝ} {col : V → D} {α β : V → C}
    {w : V → ℤ} {es : List (Event V)} {l r : List V}
    {aLog bLog : List (V × Bool)} {v : V}

theorem stack_components {u : Tangle C A B} {v : Tangle C B E}
    {t : Tangle C X Y} {w : Tangle C Y Z}
    (a : A = X) (b : E = Z) (h : HEq (u ≫ v) (t ≫ w)) : B = Y ∧ HEq v w := by
  subst X Z
  obtain ⟨i,_,j⟩ := Tangle.stack.inj (eq_of_heq h)
  exact ⟨i,j⟩

theorem all_edges {p q} (u : Twisted σ ξ η ζ α w es l r p aLog)
    (v : Twisted σ ξ η ζ β w es l r q bLog)
    (x : row (label σ η α) l = row (label σ η β) l)
    (y : row (label σ η α) r = row (label σ η β) r)
    (e : HEq p q) : ∀ a ∈ es, ∀ i ∈ a.tgt, α i = β i := by
  induction u generalizing bLog with
  | wires => simp
  | step a _ _ _ ih =>
    cases v with
    | step _ _ _ n =>
      obtain ⟨m,h⟩ := stack_components x y e
      intro b hb i hi
      rcases List.mem_cons.mp hb with rfl|c
      · exact label_eq (rows_eq m i hi)
      exact ih n m y h b c i hi

theorem row_exists (h : Label π (row (label σ η col) l) A) (u : v ∈ l) :
    Nonempty C := by
  induction l generalizing A with
  | nil => exact (List.not_mem_nil u).elim
  | cons i l =>
    cases h with
    | pair a _ =>
      cases a with
      | one i => exact ⟨i⟩

theorem edge_exists {p} {q : Tangle C A B} (u : Twisted σ ξ η ζ col w es l r p aLog)
    (v : Tint π p q) :
    ∀ a ∈ es, ∀ i ∈ a.tgt, Nonempty C := by
  induction u generalizing A B with
  | wires => simp
  | step a _ _ _ ih =>
    obtain ⟨_,_,_,s,t,rfl⟩ := v.stack_inv
    intro b hb i hi
    rcases List.mem_cons.mp hb with rfl|e
    · exact row_exists s.ends.2 hi
    exact ih t b e i hi


open Spatial LinkApprox
variable [Finite V] {m : ℕ} [NeZero m] {z : V → Fin m → E3}

theorem adjust_injective (p : Polygon z) (w : V → ℤ) :
    Function.Injective (fun a : V → C => p.adjust a w) := by
  intro a b e
  funext i
  obtain ⟨f,⟨u,_,_,_,_,h,_⟩,_⟩ := p.swept.entry (firstEdge m i)
  exact all_edges (p.swept.twist a w) (p.swept.twist b w) rfl rfl (heq_of_eq e) _ u _ h

theorem adjust_empty [IsEmpty V] (p : Polygon z) (a : V → C) (w : V → ℤ) :
    p.adjust a w = .wires .empty := by
  have t := p.swept.twist a w
  rw [p.events_empty] at t
  exact t.determined (.wires [])

theorem recover_all (p : Polygon z) (a : V → D) (w : V → ℤ)
    {q : Tangle C .empty .empty} (j : Tint π (p.adjust a w) q) :
    ∃ g : V → C, π ∘ g = a ∧ q = p.adjust g w := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    let g : V → C := fun i => isEmptyElim i
    refine ⟨g,funext (fun i => isEmptyElim i),?_⟩
    rw [adjust_empty] at j ⊢
    exact eq_of_heq j.wires_inv.2.2
  | inr e =>
    obtain ⟨f,⟨u,_,_,_,_,h,_⟩,_⟩ := p.swept.entry (firstEdge m e.some)
    have : Nonempty C := edge_exists (p.swept.twist a w) j _ u _ h
    exact recover p a w j

end LeanK6.Divisibility.ColorExpansion
end

