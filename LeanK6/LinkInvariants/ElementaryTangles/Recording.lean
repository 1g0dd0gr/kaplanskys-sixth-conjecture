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

public import LeanK6.LinkInvariants.ElementaryTangles.Sequence
public import LeanK6.LinkInvariants.HeightIntervals.Acts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tokens
open Braiding Layering LeanK6.Statements.Links CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type} {a b c d x y z : Row C}


open LinkPosition Slabs
variable {V : Type*} {σ : Equiv.Perm V} {Y : V → ℝ} {color : V → C}
    {es : List (Event V)} {s t : List V} {m : Move V}

def mark (σ : Equiv.Perm V) (Y : V → ℝ) (color : V → C) : Move V → Option (Mark C)
  | .birth _ i _ => some (.create (color i) (up σ Y i))
  | .death .. => some .erase
  | .pass .. => none
  | .cross _ _ b => some (.switch b)

def record (σ : Equiv.Perm V) (Y : V → ℝ) (color : V → C) (e : Event V) : Option (Token C) :=
  (mark σ Y color e.move).map (Prod.mk e.left.length)

theorem primitive_sequence {p} (a : Primitive σ Y color m p) :
    Sequence (((mark σ Y color m).map (Prod.mk 0)).toList)
      (translate (adjusted (label σ Y color) 0 m p)) := by
  cases a with
  | cup v i j inc hc ho =>
    exact (Sequence.atom (.birth _ _)).replace
      ((acts_cup rfl hc.symm rfl ho rfl rfl).primitive (.cup v i j inc hc ho)).symm
  | cap v i j inc hc ho =>
    exact (Sequence.atom (.death _ _)).replace
      ((acts_cap rfl rfl).primitive (.cap v i j inc hc ho)).symm
  | straight v i j inc hc ho =>
    exact (Sequence.empty _).replace
      ((acts_straight (K:=(0 : V → ℤ)) (i:=i) (j:=j) rfl rfl rfl).primitive (.straight v i j inc hc ho)).symm
  | over i j =>
    rw [adjusted_zero,Braiding.positive]
    exact Sequence.atom (.swap true _ _ _ _)
  | under i j =>
    rw [adjusted_zero,Braiding.negative]
    exact Sequence.atom (.swap false _ _ _ _)

theorem label_length (σ : Equiv.Perm V) (Y : V → ℝ) (color : V → C) (s : List V) :
    size (flatten (LinkPosition.row (label σ Y color) s)) = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change size (strand (color i) (up σ Y i) * flatten (LinkPosition.row (label σ Y color) s)) = _
    rw [size_mul,size_strand,ih,List.length_cons,add_comm]

theorem event_sequence (e : Event V) {p} (a : Primitive σ Y color e.move p) :
    Sequence (record σ Y color e).toList
      (translate (surround (label σ Y color) e (adjusted (label σ Y color) 0 e.move p))) := by
  let F := label σ Y color
  have b := ((primitive_sequence a).right (flatten (LinkPosition.row F e.right))).left
    (flatten (LinkPosition.row F e.left))
  have m : (record σ Y color e).toList =
      (((mark σ Y color e.move).map (Prod.mk 0)).toList.map
        (shift (size (flatten (LinkPosition.row F e.left))))) := by
    unfold record F
    rw [label_length]
    cases mark σ Y color e.move <;> rfl
  rw [m]
  exact b.replace (translate_surround _ _ _).symm

theorem picture_sequence {p} (a : Picture σ Y color 0 es s t p) :
    Sequence (es.filterMap (record σ Y color)) (translate p) := by
  induction a with
  | wires s => rw [List.filterMap_nil,Braiding.wires]; exact .empty _
  | step e act rest ih =>
    rw [Braiding.stack,show (e::_).filterMap (record σ Y color) =
      (record σ Y color e).toList ++ _ from by
        rw [List.filterMap_cons]
        cases record σ Y color e <;> rfl]
    exact (event_sequence e act).append ih

end LeanK6.Divisibility.Tokens
end

