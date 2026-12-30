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

public import LeanK6.LinkInvariants.PrismDecomposition.Action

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

theorem row_colors (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (col : V → C) (h : ℝ) (s : List V) :
    tags (marksAt σ ξ η ζ col h s) = cells (flatten (row (label σ η col) s)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change tag σ η col i :: _ = tag σ η col i :: _
    exact congrArg (List.cons _) ih

theorem at_placed (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (col : V → C) (h : ℝ) (s : List V)
    (a : ∀ i ∈ s, edgeAt σ ξ η i h ∈ Ioo L R) (b : s.Pairwise (LeftOf σ ξ η h)) :
    Placed L R (flatten (row (label σ η col) s)) (marksAt σ ξ η ζ col h s) := by
  refine ⟨row_colors ..,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact a i hi
  rw [Rising,marksAt,List.pairwise_map]
  exact b

theorem active_inside (b : ∀ i, ξ i ∈ Ioo L R) (a : Active σ η i h) :
    edgeAt σ ξ η i h ∈ Ioo L R := by
  rw [← coord_fraction]
  exact blend_in (b _) (b _) (Ioo_subset_Icc_self a.fraction_mem)

theorem slice_placed (ζ : V → ℝ) (col : V → C) (b : ∀ i, ξ i ∈ Ioo L R)
    (a : Slice σ ξ η h s) :
    Placed L R (flatten (row (label σ η col) s)) (marksAt σ ξ η ζ col h s) :=
  at_placed _ _ _ _ _ _ _ (fun i hi => active_inside b ((a.mem i).mp hi)) a.sorted

theorem center_inside (r : Regular ξ η) (s : NoShort σ) (b : ∀ i, ξ i ∈ Ioo L R)
    (a : AtMove σ ξ η ζ h w) : edgeAt σ ξ η w.anchor h ∈ Ioo L R := by
  cases a with
  | birth v i j yt inc | death v i j yt inc | pass v i j yt inc =>
    simp only [Move.anchor,← yt,end_value r s inc.first]
    exact b v
  | cross i j _ g => exact active_inside b g.first

theorem placed_sides [Finite V] (r : Regular ξ η) (s : NoShort σ) (col : V → C)
    (b : ∀ i, ξ i ∈ Ioo L R) (a : Valid σ ξ η ζ e) :
    let x := edgeAt σ ξ η e.move.anchor e.height
    Placed L x (flatten (row (label σ η col) e.left)) (marksAt σ ξ η ζ col e.height e.left) ∧
    Placed x R (flatten (row (label σ η col) e.right)) (marksAt σ ξ η ζ col e.height e.right) := by
  have y := a.window r s
  refine ⟨at_placed _ _ _ _ _ _ _ ?_ y.ordL,at_placed _ _ _ _ _ _ _ ?_ y.ordR⟩
  · intro i hi
    obtain ⟨m,n⟩ := (y.memL i).mp hi
    exact ⟨(active_inside b m).1,n⟩
  · intro i hi
    obtain ⟨m,n⟩ := (y.memR i).mp hi
    exact ⟨n,(active_inside b m).2⟩

end LeanK6.Divisibility.Prism
end

