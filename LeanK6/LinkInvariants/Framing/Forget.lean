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

public import LeanK6.LinkInvariants.FramedLinks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Framing
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
variable {C : Type}

def inverseCurl (a : Ends C) : Tangle C a a :=
  rightInv a ≫ wires a ⊠ cupR a ≫ assocInv a a a.turn ≫ under a a ⊠ wires a.turn ≫
    assoc a a a.turn ≫ wires a ⊠ capL a ≫ right a

inductive Same : ∀ {a b : Ends C}, Tangle C a b → Tangle C a b → Prop
  | framed {a b : Ends C} {f g : Tangle C a b} : Isotopic f g → Same f g
  | positive (i : C) (o : Bool) : Same (curlR (strand i o)) (wires (strand i o))
  | negative (i : C) (o : Bool) : Same (inverseCurl (strand i o)) (wires (strand i o))
  | symm {a b : Ends C} {f g : Tangle C a b} : Same f g → Same g f
  | trans {a b : Ends C} {f g h : Tangle C a b} : Same f g → Same g h → Same f h
  | stack {a b c : Ends C} {f g : Tangle C a b} {h k : Tangle C b c} :
      Same f g → Same h k → Same (f ≫ h) (g ≫ k)
  | beside {a b c d : Ends C} {f g : Tangle C a b} {h k : Tangle C c d} :
      Same f g → Same h k → Same (f ⊠ h) (g ⊠ k)

def OrientedLink (C : Type) : Type := Quot (@Same C empty empty)

def forget (L : FramedLink C) : OrientedLink C :=
  Quot.lift (Quot.mk Same) (fun _ _ h => Quot.sound (.framed h)) L

theorem onto (U : OrientedLink C) : ∃ L : FramedLink C, forget L = U := by
  obtain ⟨f⟩ := U
  exact ⟨Quot.mk Isotopic f,rfl⟩

theorem same_iff {f g : Tangle C empty empty} :
    forget (Quot.mk Isotopic f) = forget (Quot.mk Isotopic g) ↔ Same f g := by
  let R : Setoid (Tangle C empty empty) := ⟨Same,fun t => Same.framed (.refl t),Same.symm,Same.trans⟩
  exact ⟨fun h => @Quotient.exact _ R f g h,fun h => Quot.sound h⟩

end LeanK6.Divisibility.Framing
end
