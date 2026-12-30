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

public import LeanK6.LinkInvariants.PrismDecomposition.Placed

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

theorem Identifies.stage {p : a ⟶ b} {q : c ⟶ d} (u : Identifies p q)
    (A : Placed L R c l) (B : Placed L R d r)
    (f : Placed L R a l → Placed L R b r → Stage L R h k p l r P) :
    Stage L R h k q l r P := by
  cases u
  exact f A B

def panel (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (col : V → C) (h k : ℝ) (s : List V) :=
  wires h k (marksAt σ ξ η ζ col h s) (marksAt σ ξ η ζ col k s)

theorem event_stage [Finite V] {p}
    (r : Regular ξ η) (s : NoShort σ) (b : ∀ i, ξ i ∈ Ioo L R)
    (v : Valid σ ξ η ζ e) (d : StrictDepth σ η ζ e) (u : Primitive σ η col e.move p)
    (y : e.height ∈ Ioo h k)
    (A : Slice σ ξ η h e.src) (B : Slice σ ξ η k e.tgt) :
    Stage L R h k (Movies.read (surround (label σ η col) e p))
      (marksAt σ ξ η ζ col h e.src) (marksAt σ ξ η ζ col k e.tgt)
      (panel σ ξ η ζ col h e.height e.src ⊔ panel σ ξ η ζ col e.height k e.tgt) := by
  obtain ⟨a,f⟩ := placed_sides r s col b v
  refine (surround_read (label σ η col) e p).stage
    (slice_placed ζ col b A) (slice_placed ζ col b B) ?_
  intro l q
  have w := (primitive_cue r s v.action d u).stage a f
    (center_inside r s b v.action) y l q
  simpa only [panel,Event.src,Event.tgt,marksAt,List.map_append] using w

end LeanK6.Divisibility.Prism
end

