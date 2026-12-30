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

public import LeanK6.LinkInvariants.ColoredTangles.Components

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ColorExpansion
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open Tints LinkPosition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {C D V : Type} {π : C → D}
    {a b c d e : Ends D} {A B E F X Y Z : Ends C}

def lower (π : C → D) : Ends C → Ends D
  | .empty => .empty
  | .strand i o => .strand (π i) o
  | .beside a b => .beside (lower π a) (lower π b)

theorem lower_eq (w : Label π a A) : lower π A = a := by
  induction w with
  | nil => rfl
  | one _ _ _ h => rw [lower,h]
  | pair _ _ i j => rw [lower,i,j]

def project (π : C → D) : {A B : Ends C} → Tangle C A B → Tangle D (lower π A) (lower π B)
  | _,_,.wires _ => .wires _
  | _,_,.stack f g => .stack (project π f) (project π g)
  | _,_,.beside f g => .beside (project π f) (project π g)
  | _,_,.assoc _ _ _ => .assoc _ _ _
  | _,_,.assocInv _ _ _ => .assocInv _ _ _
  | _,_,.left _ => .left _
  | _,_,.leftInv _ => .leftInv _
  | _,_,.right _ => .right _
  | _,_,.rightInv _ => .rightInv _
  | _,_,.over _ _ => .over _ _
  | _,_,.under _ _ => .under _ _
  | _,_,.cup i o => .cup (π i) o
  | _,_,.cap i o => .cap (π i) o

theorem same_beside {f : Tangle D a b} {g : Tangle D c d}
    {u v x y : Ends D} {s : Tangle D u v} {t : Tangle D x y}
    (i : a = u) (j : b = v) (k : c = x) (l : d = y) (p : HEq f s) (q : HEq g t) :
    HEq (f ⊠ g) (s ⊠ t) := by
  subst u v x y;cases p;cases q;rfl

theorem projected {p : Tangle D a b} {q : Tangle C A B} (u : Tint π p q) :
    HEq (project π q) p := by
  induction u with
  | wires i => rw [project,lower_eq i]
  | stack p q i j => exact heq_stack (lower_eq p.ends.1) (lower_eq p.ends.2) (lower_eq q.ends.2) i j
  | beside p q i j =>
    exact same_beside (lower_eq p.ends.1) (lower_eq p.ends.2) (lower_eq q.ends.1)
      (lower_eq q.ends.2) i j
  | assoc i j k | assocInv i j k =>
    obtain rfl := lower_eq i;obtain rfl := lower_eq j;obtain rfl := lower_eq k;rfl
  | left i | leftInv i | right i | rightInv i => obtain rfl := lower_eq i;rfl
  | over i j | under i j => obtain rfl := lower_eq i;obtain rfl := lower_eq j;rfl
  | cup _ _ _ i | cap _ _ _ i => cases i;rfl

theorem unique_projection {p p' : Tangle D a b} {q : Tangle C A B} (u : Tint π p q)
    (v : Tint π p' q) : p = p' := eq_of_heq ((projected u).symm.trans (projected v))

end LeanK6.Divisibility.ColorExpansion
end

