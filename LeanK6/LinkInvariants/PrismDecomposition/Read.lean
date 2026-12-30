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

public import LeanK6.LinkInvariants.PrismDecomposition.Span

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Prism
open CategoryTheory LeanK6.Statements.Links
open Movies Bands Strands LinkApprox LinkPosition Set
open Braiding (Row cells flatten)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C D V : Type} {a b c d : Row C} {A B E F : Ends C}
    {L R h k m x z t u : ℝ} {l r f g : Lineup C} {P Q : Pattern C}

variable {σ : Equiv.Perm V} {ξ η ζ : V → ℝ} {col : V → C} {i j v : V}
    {e : Event V} {es : List (Event V)} {w : Move V} {s t : List V}

theorem event_piece [Finite V] {p}
    (r : Regular ξ η) (s : NoShort σ) (b : ∀ i, ξ i ∈ Ioo L R)
    (v : Valid σ ξ η ζ e) (d : StrictDepth σ η ζ e) (u : Primitive σ η col e.move p)
    (y : e.height ∈ Ioo h k)
    (c : LinkPosition.Clear σ ξ η e.height h) (f : LinkPosition.Clear σ ξ η e.height k) :
    Stage L R h k (Movies.read (surround (label σ η col) e p))
      (marksAt σ ξ η ζ col h e.src) (marksAt σ ξ η ζ col k e.tgt)
      (piece σ ξ η ζ col h k) := by
  have x := v.before _ y.1 c
  have z := v.after _ y.2 f
  have n : ∀ i, η i ≠ η (σ i) := fun i => r.inj.ne (s.step i)
  rw [piece_split _ _ _ _ _ y,← panel_eq (before_gap x y.1 c) n,
    ← panel_eq (after_gap z y.2 f) n]
  exact event_stage r s b v d u y x z

theorem realizes_stage [Finite V] {p}
    (r : Regular ξ η) (n : NoShort σ) (b : ∀ i, ξ i ∈ Ioo L R)
    (v : Realizes σ ξ η ζ col es s t p)
    (d : ∀ e ∈ es, StrictDepth σ η ζ e)
    (g : Span σ ξ η h k es) (a : Slice σ ξ η h s) :
    Stage L R h k (Movies.read p) (marksAt σ ξ η ζ col h s) (marksAt σ ξ η ζ col k t)
      (piece σ ξ η ζ col h k) := by
  induction v generalizing h with
  | wires s =>
    obtain ⟨u,w⟩ := g.flat a
    rw [← panel_eq u (fun i => r.inj.ne (n.step i))]
    exact Stage.idle g.proper (slice_placed ζ col b a) (slice_placed ζ col b w)
  | step e v u q ih =>
    obtain ⟨m,y,j,f,w⟩ := g.split
    have z : m ∈ Ioo h k := ⟨y.1.trans y.2,w.proper⟩
    rw [piece_split _ _ _ _ _ z]
    exact (event_piece r n b v (d e (.head _)) u y j f).seq
      (ih (fun i hi => d i (.tail _ hi)) w (v.after _ y.2 f))

end LeanK6.Divisibility.Prism
end

