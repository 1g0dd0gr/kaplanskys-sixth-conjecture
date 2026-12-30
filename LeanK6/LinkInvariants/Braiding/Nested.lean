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

public import LeanK6.LinkInvariants.Braiding.Normal
public import LeanK6.LinkInvariants.Links

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c d u v w x y z : Row C}

abbrev upEnds : List C → Ends C := Closure.ends

abbrev lower (z : Ends C) : (1 : Row C) ⟶ flatten z * flatten z.turn :=
  translate (Tangle.cupR z)

abbrev upper (z : Ends C) : flatten z * flatten z.turn ⟶ (1 : Row C) :=
  translate (Tangle.capL z)

theorem lower_more (t : C) (z : Ends C) :
    lower ((Ends.strand t true).beside z) =
      cup t true ≫ ((𝟙 (pos t) ⊚ lower z) ⊚ 𝟙 (neg t)) := by
  unfold lower
  conv_lhs => rw [Tangle.cupR]
  simp only [stack,beside,rightInv,wires,assoc,assocInv]
  erw [both_id]
  repeat first | erw [Category.id_comp] | erw [Category.comp_id]
  rfl

theorem upper_more (t : C) (z : Ends C) :
    upper ((Ends.strand t true).beside z) =
      ((𝟙 (pos t) ⊚ upper z) ⊚ 𝟙 (neg t)) ≫ cap t false := by
  unfold upper
  conv_lhs => rw [Tangle.capL]
  simp only [stack,beside,right,wires,assoc,assocInv]
  erw [both_id]
  repeat first | erw [Category.id_comp] | erw [Category.comp_id]
  rfl

def traceEnds (z : Ends C) (f : a*flatten z ⟶ b*flatten z) : a ⟶ b :=
  (𝟙 a ⊚ lower z) ≫ (f ⊚ 𝟙 (flatten z.turn)) ≫ (𝟙 b ⊚ upper z)

theorem trace_empty (f : a ⟶ b) : traceEnds (a:=a) (b:=b) .empty f = f := by
  unfold traceEnds lower upper
  simp only [Tangle.cupR,Tangle.capL, leftInv]
  erw [left,both_id,both_id,Category.id_comp,Category.comp_id,both_nil]

theorem trace_more (t : C) (z : Ends C)
    (f : a*pos t*flatten z ⟶ b*pos t*flatten z) :
    traceEnds (a:=a) (b:=b) ((Ends.strand t true).beside z) f =
      traceR t (traceEnds z f) := by
  unfold traceEnds traceR
  erw [lower_more,upper_more,← pad_left,← pad_left,← pad_right,← pad_right,
    Category.assoc, pad_pair f (flatten z.turn) (neg t)]
  erw [← pad_mix a,← pair_pad a,← pad_mix b,← pair_pad b]
  erw [Category.assoc,Category.assoc]

theorem one_braid {f : a ⟶ b} (h : Traced f) :
    ∃ (l : List C) (g : a*flatten (upEnds l) ⟶ b*flatten (upEnds l)),
      Braid g ∧ traceEnds (upEnds l) g = f := by
  induction h with
  | braid h => exact ⟨[],_,h,trace_empty _⟩
  | @close x y t f h ih =>
    obtain ⟨l,g,hg,e⟩ := ih
    exact ⟨t::l,g,hg,(trace_more (a:=x) (b:=y) t (upEnds l) g).trans (congrArg (traceR t) e)⟩

end LeanK6.Divisibility.Braiding
end
