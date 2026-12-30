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

public import LeanK6.LinkInvariants.BandMoves.Birth
public import LeanK6.LinkInvariants.BandMoves.Death
public import LeanK6.LinkInvariants.BandMoves.Hook
public import LeanK6.LinkInvariants.BandMoves.Snake
public import LeanK6.LinkInvariants.BandMoves.Distant
public import LeanK6.LinkInvariants.BandMoves.Double
public import LeanK6.LinkInvariants.BandMoves.Braid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

theorem edit {F G : Raw C a b} (u : Edit F G) : Relates F G := by
  cases u with
  | distant i j w => exact distant i j w
  | cancel s i j => exact cancel s i j
  | triple i j k => exact triple i j k
  | below s i j => exact below s i j
  | above s i j => exact above s i j
  | straighten i => exact straighten i
  | straighten' i => exact straighten' i
  | hook s i => exact hook s i

theorem realize {F G : Raw C a b} (u : Agrees F G) : Relates F G := by
  induction u with
  | refl f => exact .refl f
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | seq _ _ i j => exact i.seq j
  | pad l r _ i => exact i.pad l r
  | start f =>
    obtain ⟨_,_,_,p⟩ := somewhere f
    exact .of_layout zero_lt_one p.cut_first p
  | stop f =>
    obtain ⟨_,_,_,p⟩ := somewhere f
    exact .of_layout zero_lt_one p.cut_last p
  | assoc f g h =>
    obtain ⟨_,_,_,p⟩ := somewhere ((f ≫ₚ g) ≫ₚ h)
    exact .of_layout zero_lt_one p p.join
  | move w => exact edit w

end LeanK6.Divisibility.Bands
end

