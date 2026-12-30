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

public import LeanK6.LinkInvariants.PrismDecomposition.Stage
public import LeanK6.LinkInvariants.GeneralPosition.Reheight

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

def tag (σ : Equiv.Perm V) (η : V → ℝ) (col : V → C) (i : V) : Movies.End C :=
  (col i,up σ η i)

def marksAt (σ : Equiv.Perm V) (ξ η ζ : V → ℝ) (col : V → C) (h : ℝ) (s : List V) : Lineup C :=
  s.map fun i => (tag σ η col i,edgeAt σ ξ η i h,edgeAt σ ζ η i h)

theorem Cue.retype {f : Tangle C A B} {g : Tangle C E F}
    (i : E = A) (j : F = B) (v : HEq g f) (w : Cue x (Movies.read f) l r) :
    Cue x (Movies.read g) l r := by
  subst E F;cases v;exact w

theorem cup_cue (a : col i = col j) (b : up σ η j = !up σ η i) (x z : ℝ) :
    Cue x (Movies.read (drawCup a b)) [] [(tag σ η col i,x,z),(tag σ η col j,x,z)] := by
  refine Cue.retype (f:=Tangle.cup (col i) (up σ η i)) ?_ ?_ ?_ ?_
  · rfl
  · simp [block,label,← a,b]
  · unfold drawCup; apply Tints.shift₂_heq
  simp only [tag,← a,b]
  exact Cue.play (.cup (tag σ η col i)) z 0 trivial

theorem cap_cue (a : col i = col j) (b : up σ η i = !up σ η j) (x z : ℝ) :
    Cue x (Movies.read (drawCap a b)) [(tag σ η col i,x,z),(tag σ η col j,x,z)] [] := by
  refine Cue.retype (f:=Tangle.cap (col j) (up σ η j)) ?_ ?_ ?_ ?_
  · simp [block,label,a,b]
  · rfl
  · unfold drawCap; apply Tints.shift₂_heq
  simp only [tag,a,b]
  exact Cue.play (.cap (tag σ η col j)) z 0 trivial

theorem pass_cue (a : col i = col j) (b : up σ η i = up σ η j) (x z : ℝ) :
    Cue x (Movies.read (drawPass a b)) [(tag σ η col i,x,z)] [(tag σ η col j,x,z)] := by
  refine Cue.retype (f:=Tangle.wires (.strand (col i) (up σ η i))) ?_ ?_ ?_ ?_
  · rfl
  · simp [block,label,← a,← b]
  · unfold drawPass; apply Tints.shift₂_heq
  simp only [tag,← a,← b]
  exact Cue.stay (tag σ η col i) z

theorem end_value (r : Regular ξ η) (s : NoShort σ) (a : σ i = v ∨ i = v)
    (z : V → ℝ) : edgeAt σ z η i (η v) = z v := by
  have d := r.inj.ne (s.step i)
  rcases a with rfl|rfl
  · simpa [coord] using edgeAt_coord d z 1
  · simp


theorem primitive_cue {p : Tangle C (block (label σ η col) w.src) (block (label σ η col) w.tgt)}
    (r : Regular ξ η) (s : NoShort σ) (v : AtMove σ ξ η ζ h w)
    (d : ∀ i j b, w = .cross i j b →
      if b then edgeAt σ ζ η j h < edgeAt σ ζ η i h else edgeAt σ ζ η i h < edgeAt σ ζ η j h)
    (u : Primitive σ η col w p) :
    Cue (edgeAt σ ξ η w.anchor h) (Movies.read p)
      (marksAt σ ξ η ζ col h w.src) (marksAt σ ξ η ζ col h w.tgt) := by
  cases u with
  | cup v' i j a e f =>
    cases v with
    | birth _ _ _ g =>
      rw [← g]
      simp only [Move.anchor,marksAt,Move.src,Move.tgt,List.map_nil,List.map_cons,
        end_value r s a.first,end_value r s a.second]
      exact cup_cue e f _ _
  | cap v' i j a e f =>
    cases v with
    | death _ _ _ g =>
      rw [← g]
      simp only [Move.anchor,marksAt,Move.src,Move.tgt,List.map_nil,List.map_cons,
        end_value r s a.first,end_value r s a.second]
      exact cap_cue e f _ _
  | straight v' i j a e f =>
    cases v with
    | pass _ _ _ g =>
      rw [← g]
      simp only [Move.anchor,marksAt,Move.src,Move.tgt,List.map_nil,List.map_cons,
        end_value r s a.first,end_value r s a.second]
      exact pass_cue e f _ _
  | over i j =>
    cases v with
    | cross _ _ _ g =>
      simp only [Move.anchor,marksAt,Move.src,Move.tgt,List.map_nil,List.map_cons,← g.equal]
      exact Cue.play (.cross true (tag σ η col i) (tag σ η col j))
        (edgeAt σ ζ η i h) (edgeAt σ ζ η j h) (d i j true rfl)
  | under i j =>
    cases v with
    | cross _ _ _ g =>
      simp only [Move.anchor,marksAt,Move.src,Move.tgt,List.map_nil,List.map_cons,← g.equal]
      exact Cue.play (.cross false (tag σ η col i) (tag σ η col j))
        (edgeAt σ ζ η i h) (edgeAt σ ζ η j h) (d i j false rfl)

end LeanK6.Divisibility.Prism
end

