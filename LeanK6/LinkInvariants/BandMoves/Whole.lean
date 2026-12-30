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

public import LeanK6.LinkInvariants.BandMoves.Edits
public import LeanK6.LinkInvariants.Strands.Closed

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

variable {F G : Raw C 1 1} {P Q : Pattern C}

def Whole (F : Raw C 1 1) (P : Pattern C) :=
  ∃ L R h k, L < R ∧ Lays L R F h k [] [] P

theorem Whole.equal (a : Whole F P) (b : Whole F Q) : Deform (space C) P Q := by
  obtain ⟨x₀,x₁,s,t,u,i⟩ := a
  obtain ⟨y₀,y₁,p,q,_,j⟩ := b
  obtain ⟨L,z⟩ := exists_lt (min x₀ y₀)
  obtain ⟨R,z'⟩ := exists_gt (max x₁ y₁)
  obtain ⟨h,w⟩ := exists_lt (min s p)
  obtain ⟨k,w'⟩ := exists_gt (max t q)
  obtain ⟨a,a'⟩ := lt_min_iff.mp z
  obtain ⟨b,b'⟩ := max_lt_iff.mp z'
  obtain ⟨c,c'⟩ := lt_min_iff.mp w
  obtain ⟨d,d'⟩ := max_lt_iff.mp w'
  obtain ⟨_,v⟩ := layout ((a.trans u).trans b) ((c.trans i.height).trans d) F
    (placed_empty ..) (placed_empty ..)
  have e := ((around a b c d i v).symm.trans (around a' b' c' d' j v)).widen (box_closed _ _ _ _)
  simpa only [wires_nil,bot_sup_eq,sup_bot_eq] using e

theorem Whole.deform (a : Whole F P) (b : Whole G Q) (w : Agrees F G) :
    Deform (space C) P Q := by
  obtain ⟨_,_,_,_,l,r,_,_,u,f,g,v⟩ := realize w
  have x := f.low.empty
  have y := f.high.empty
  subst l r
  exact (a.equal ⟨_,_,_,_,u,f⟩).trans
    ((v.widen (box_closed _ _ _ _)).trans (Whole.equal ⟨_,_,_,_,u,g⟩ b))

end LeanK6.Divisibility.Bands
end

