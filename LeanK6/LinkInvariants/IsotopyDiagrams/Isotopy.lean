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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Kink

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

variable {A B E F X Y Z : Ends C}

variable {f g : Tangle C A B}

theorem read_isotopic (r : Isotopic f g) : read f = read g := by
  induction r with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | stack _ _ i j => rw [read_stack,read_stack,i,j]
  | beside _ _ i j => rw [read_beside,read_beside,i,j]
  | wires_stack f => exact Category.id_comp (read f)
  | stack_wires f => exact Category.comp_id (read f)
  | stack_assoc f g h => exact Category.assoc (read f) (read g) (read h)
  | wires_beside a b => exact side_both (flatten a) (flatten b)
  | slide f g h k => exact (side_comp (read f) (read h) (read g) (read k)).symm
  | assoc_natural f g h =>
    simp only [read]
    erw [Category.comp_id,Category.id_comp,side_assoc]
  | assoc_inv | inv_assoc | left_inv | inv_left | right_inv | inv_right =>
    simp only [read]
    exact Category.id_comp _
  | left_natural f =>
    simp only [read]
    erw [Category.comp_id,Category.id_comp]
    exact one_side _
  | right_natural f =>
    simp only [read]
    erw [Category.comp_id,Category.id_comp]
    exact side_one _
  | pentagon =>
    simp only [read,side_both]
    erw [Category.id_comp,Category.id_comp]
    rfl
  | triangle =>
    simp only [read,side_both]
    erw [Category.id_comp]
    rfl
  | over_natural f g => exact (glide f).natural (glide g) _
  | over_under a b => exact cancel true a b
  | under_over a b => exact cancel false a b
  | over_left a b c =>
    simp only [read]
    erw [Category.id_comp,Category.comp_id,Category.comp_id]
    exact cross_left _ _ _ _
  | over_right a b c =>
    simp only [read]
    erw [Category.id_comp,Category.comp_id,Category.comp_id]
    exact cross_right _ _ _ _
  | straighten i o =>
    simp only [read]
    erw [Category.id_comp,Category.comp_id,Category.comp_id]
    exact snake (i,o)
  | straighten' i o =>
    simp only [read]
    erw [Category.id_comp,Category.comp_id,Category.comp_id]
    exact snake' (i,o)
  | full_turn f => exact full_turn f
  | curls i o => exact (right_kink i o).trans (left_kink i o).symm

theorem read_same (r : Framing.Same f g) : read f = read g := by
  induction r with
  | framed h => exact read_isotopic h
  | positive i o => exact right_kink i o
  | negative i o => exact inverse_kink i o
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | stack _ _ i j => rw [read_stack,read_stack,i,j]
  | beside _ _ i j => rw [read_beside,read_beside,i,j]

theorem agreement {p q : Raw C (flatten A) (flatten B)}
    (u : movie p = read f) (v : movie q = read g) (r : Framing.Same f g) : Agrees p q :=
  (raw_eq _ _).mp (u.trans ((read_same r).trans v.symm))

end LeanK6.Divisibility.Movies
end

