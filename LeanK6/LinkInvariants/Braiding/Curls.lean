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

public import LeanK6.LinkInvariants.Braiding.Exchange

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

def traceR (t : C) (f : a * pos t ⟶ b * pos t) : a ⟶ b :=
  (𝟙 a ⊚ cup t true) ≫ (f ⊚ 𝟙 (neg t)) ≫ (𝟙 b ⊚ cap t false)

def traceL (t : C) (f : pos t * a ⟶ pos t * b) : a ⟶ b :=
  (cup t false ⊚ 𝟙 a) ≫ (𝟙 (neg t) ⊚ f) ≫ (cap t true ⊚ 𝟙 b)

def twist (s : Bool) (t : C) : pos t ⟶ pos t :=
  traceR t (cross s (pos t) (pos t))

def twistLeft (s : Bool) (t : C) : pos t ⟶ pos t :=
  traceL t (cross s (pos t) (pos t))

theorem curls (t : C) : twist true t = twistLeft true t := by
  have h := translate_eq (Isotopic.curls t true)
  simp only [Tangle.curlR,Tangle.curlL,Tangle.cupL,Tangle.cupR,Tangle.capL,Tangle.capR,
    stack,beside,wires,leftInv,rightInv,left,right,assoc,assocInv,positive,creation,contraction] at h
  repeat first | erw [Category.id_comp] at h | erw [Category.comp_id] at h
  unfold twist twistLeft traceR traceL
  erw [← Category.assoc,← Category.assoc]
  exact h

@[reassoc] theorem cross_cap (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (cross s x (strand t (!o)) ⊚ 𝟙 (strand t o)) ≫
      (𝟙 (strand t (!o)) ⊚ cross s x (strand t o)) ≫ (cap t o ⊚ 𝟙 x) =
      𝟙 x ⊚ cap t o := by
  have h := natural s (𝟙 x) (cap t o)
  erw [cross_nil,Category.comp_id, cross_right, Category.assoc] at h
  exact h.symm

@[reassoc] theorem cup_cross (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (𝟙 x ⊚ cup t o) ≫ (cross s x (strand t o) ⊚ 𝟙 (strand t (!o))) ≫
      (𝟙 (strand t o) ⊚ cross s x (strand t (!o))) =
      cup t o ⊚ 𝟙 x := by
  have h := natural s (𝟙 x) (cup t o)
  erw [cross_nil,Category.id_comp,cross_right] at h
  exact h

@[reassoc] theorem cap_cross (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (𝟙 (strand t (!o)) ⊚ cross s (strand t o) x) ≫
      (cross s (strand t (!o)) x ⊚ 𝟙 (strand t o)) ≫ (𝟙 x ⊚ cap t o) =
      cap t o ⊚ 𝟙 x := by
  have h := natural s (cap t o) (𝟙 x)
  erw [nil_cross,Category.comp_id,cross_left,Category.assoc] at h
  exact h.symm

@[reassoc] theorem cross_cup (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (cup t o ⊚ 𝟙 x) ≫ (𝟙 (strand t o) ⊚ cross s (strand t (!o)) x) ≫
      (cross s (strand t o) x ⊚ 𝟙 (strand t (!o))) =
      𝟙 x ⊚ cup t o := by
  have h := natural s (cup t o) (𝟙 x)
  erw [nil_cross,Category.id_comp,cross_left] at h
  exact h

end LeanK6.Divisibility.Braiding
end
