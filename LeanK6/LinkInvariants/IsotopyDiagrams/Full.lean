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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Turning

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

theorem rightDual (A : Ends C) :
    Dual (flatten A) (flatten A.turn) (read (Tangle.cupR A)) (read (Tangle.capR A)) := by
  induction A with
  | empty => exact dual_one C
  | strand i o => exact dual_pin (i,o)
  | beside A B u v =>
    rw [read_cupR,read_capR]
    exact u.tensor v

theorem leftDual (A : Ends C) :
    Dual (flatten A.turn) (flatten A) (read (Tangle.cupL A)) (read (Tangle.capL A)) := by
  induction A with
  | empty => exact dual_one C
  | strand i o =>
    cases o
    · exact dual_pin (i,true)
    exact dual_pin (i,false)
  | beside A B u v =>
    rw [read_cupL,read_capL]
    exact v.tensor u

theorem Dual.rotateR {i : (1 : Row C) ⟶ a*x} {p : x*a ⟶ (1 : Row C)}
    {q : y*b ⟶ (1 : Row C)} {f : a ⟶ b} {g : y ⟶ x}
    (u : Dual a x i p) (v : Bends p q f g) :
    (𝟙 y ⊛ i) ≫ (𝟙 y ⊛ f ⊛ 𝟙 x) ≫ (q ⊛ 𝟙 x) = g := by
  unfold Bends at v
  rw [← pad_mix,pad_right,v,← pad_right,← pad_pair,← Category.assoc,
    ← exchange,side_one,Category.assoc,u.zag]
  exact Category.comp_id g

theorem Dual.rotateL {i : (1 : Row C) ⟶ x*a} {p : a*x ⟶ (1 : Row C)}
    {q : b*y ⟶ (1 : Row C)} {f : a ⟶ b} {g : y ⟶ x}
    (u : Dual x a i p) (v : Bends q p g f) :
    (i ⊛ 𝟙 y) ≫ ((𝟙 x ⊛ f) ⊛ 𝟙 y) ≫ (𝟙 x ⊛ q) = g := by
  unfold Bends at v
  rw [pad_mix,pad_left,← v,← pad_left,← pair_pad,← Category.assoc,exchange,
    one_side,Category.assoc,u.zig]
  exact Category.comp_id g

theorem full_turn (f : Tangle C A B) : read f.turnR = read f.turnL := by
  rw [read_turnR,read_turnL]
  obtain ⟨g,h⟩ := rotates f
  exact ((rightDual A).rotateR h.right).trans ((leftDual A).rotateL h.left).symm

end LeanK6.Divisibility.Movies
end

