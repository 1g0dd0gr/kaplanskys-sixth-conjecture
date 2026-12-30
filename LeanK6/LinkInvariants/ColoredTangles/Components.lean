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

public import LeanK6.LinkInvariants.ColoredTangles.Rows
public import LeanK6.LinkInvariants.ColoredTangles.Lift
public import LeanK6.LinkInvariants.Strands.Reduction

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

theorem read_closed [Finite I] {q : Tangle C .empty .empty} (h : Trace σ ξ η ζ es)
    (r : Regular ξ η) (s : NoShort σ) (u : Aligned σ ξ η ζ π col k es [] [] q α) :
    (∀ i, π (α i) = col i) ∧ ∀ i, α (σ i) = α i := by
  constructor
  · intro i
    obtain ⟨e,⟨a,_,_,_,_,b,_⟩,_⟩ := h.entry r s i
    exact (u.2.1 e a).1 i (.inr b)
  intro i
  obtain ⟨e,⟨a,_,b⟩,_⟩ := h.vertex r s (σ i)
  simpa only [Equiv.symm_apply_apply] using ((u.2.1 e a).2 _ b).symm

open Spatial LinkApprox

theorem recover [Finite I] [Nonempty C] {n : ℕ} [NeZero n] {v : I → Fin n → E3}
    (p : Polygon v) (a : I → D) (w : I → ℤ) {q : Tangle C .empty .empty}
    (j : Tint π (p.adjust a w) q) :
    ∃ g : I → C, π ∘ g = a ∧ q = p.adjust g w := by
  have t := p.swept.trace
  obtain ⟨β,b⟩ := align p.regular p.short (p.swept.twist a w) j rfl t.sound t.increasing
  have s := b β (fun _ _ _ _ => rfl)
  obtain ⟨h,l⟩ := read_closed t p.regular p.short s
  let g := β ∘ firstEdge n
  have e : β = along n g := by
    funext i
    exact congrArg (componentColor l) (cycle_component i.1 i.2)
  refine ⟨g,funext (fun i => h (firstEdge n i)),?_⟩
  rw [e] at s h
  exact eq_of_heq (s.2.2 (p.swept.twist g w) h)

theorem refine_colors : Strands.RefineColors := by
  intro C B D _ _ _ n m _ _ v w p q a b h k e
  have t := (Braiding.depicted (p.adjust a h) (q.adjust b k)).mp e
  have f := twist_tint (π:=a) (p.swept.twist a h) (p.swept.twist id h) (fun _ => rfl)
  obtain ⟨_,s,j⟩ := (isotopic a t).1 f
  obtain ⟨g,r,rfl⟩ := recover q b k s
  exact ⟨g,r,Quot.sound j⟩

end LeanK6.Divisibility.Tints
end

