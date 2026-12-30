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

public import LeanK6.LinkInvariants.Braiding.Bundles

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

theorem Gate.finish_pair (t : C) : Gate (cap t true) := by
  intro w a b f hf
  have h := (state_pos_sign t false w (b:=b) _).mp
    ((state_neg t (pos t * w) (b:=b) f).mp hf)
  have k := h.post ((Traced.curl false t).front hf.up.2)
  have l := (k.pre ((Traced.curl true t).back hf.up.1)).pre
    (Traced.braid (.cross true hf.up.1 (up_pos t)))
  unfold takePos at l
  erw [← pair_pad,Category.assoc _ (cross false (pos t) (w*b))] at l
  erw [close_pair t (b:=w*b),left_to_right]
  exact State.close (b:=b) t l

theorem Gate.downward (t : C) (o : Bool) : Gate (cap t o) := by
  cases o
  · have e := (pos_neg true t t).thenDo
      (((on_pos (Traced.curl true t)).front (neg t)).thenDo (finish_pair t))
    erw [twist_cap false t,cancel_assoc true] at e
    exact e
  · exact finish_pair t

theorem gate {a b : Ends C} (t : Tangle C a b) : Gate (translate t) := by
  induction t with
  | wires a => erw [wires]; exact .wire _
  | stack f g hf hg => rw [stack]; exact hf.thenDo hg
  | beside f g hf hg => rw [beside]; exact hf.pair hg
  | assoc a b c => erw [assoc]; exact .wire _
  | assocInv a b c => erw [assocInv]; exact .wire _
  | left a => erw [left]; exact .wire _
  | leftInv a => erw [leftInv]; exact .wire _
  | right a => erw [right]; exact .wire _
  | rightInv a => erw [rightInv]; exact .wire _
  | over a b => erw [positive]; exact .bundle true _ _
  | under a b => erw [negative]; exact .bundle false _ _
  | cup t o => erw [creation]; exact .upward t o
  | cap t o => erw [contraction]; exact .downward t o

theorem normal_form (t : Tangle C .empty .empty) : Traced (translate t) := by
  have h : Gate (x:=(1 : Row C)) (y:=1) (translate t) := gate t
  have f := h (w:=1) (a:=1) (b:=1) (f:=𝟙 1)
    ((state_one _).mpr (.braid (.wire up_nil)))
  erw [Category.id_comp,both_nil] at f
  exact (state_one _).mp f

end LeanK6.Divisibility.Braiding
end
