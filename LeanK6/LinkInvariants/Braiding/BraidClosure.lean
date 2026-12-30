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

public import LeanK6.LinkInvariants.Braiding.Spelling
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

def closed {A : Ends C} (d : Tangle C A A) : Tangle C .empty .empty :=
  Tangle.stack (Tangle.stack (Tangle.cupR A) (.beside d (.wires A.turn))) (Tangle.capL A)

theorem translated_closure {A : Ends C} (d : Tangle C A A) :
    translate (closed d) = traceEnds (a:=1) (b:=1) A (translate d) := by
  unfold closed traceEnds
  erw [stack,stack,beside,wires,Category.assoc,nil_both,nil_both]

theorem alexander (t : Tangle C .empty .empty) :
    ∃ (l : List C) (u : Script l l), NoBends u.draw ∧ Isotopic t (closed u.draw) := by
  obtain ⟨l,g,hg,e⟩ := one_braid (normal_form t)
  obtain ⟨u,k⟩ := braid_script (p:=l) (q:=l) hg
  refine ⟨l,u,u.noBends,(depicted _ _).mp ?_⟩
  rw [← translate_closed,← translate_closed (closed u.draw)]
  unfold Script.read at k
  erw [translated_closure,k,e]

theorem braid_closure (L : FramedLink C) :
    ∃ (l : List C) (u : Script l l), NoBends u.draw ∧ L = Closure.close u.draw := by
  obtain ⟨t⟩ := L
  obtain ⟨l,u,hd,h⟩ := alexander t
  exact ⟨l,u,hd, Quot.sound h⟩

end LeanK6.Divisibility.Braiding
end
