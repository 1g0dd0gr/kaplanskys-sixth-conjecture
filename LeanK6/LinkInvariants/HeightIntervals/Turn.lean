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

public import LeanK6.LinkInvariants.HeightIntervals.Switch
public import LeanK6.LinkInvariants.Braiding.Twist

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}

namespace Turn

variable {u : Row C}

def birth (t : C) (o : Bool) : (1 : Row C) ⟶ strand t (!o) * strand t o :=
  match o with
  | false => cup t true
  | true => cup t false

def death (t : C) (o : Bool) : strand t o * strand t (!o) ⟶ (1 : Row C) :=
  match o with
  | false => cap t true
  | true => cap t false

def right (s : Bool) (t : C) (o : Bool) : strand t o ⟶ strand t o :=
  (𝟙 (strand t o) ⊚ cup t o) ≫ (cross s (strand t o) (strand t o) ⊚ 𝟙 (strand t (!o))) ≫
    (𝟙 (strand t o) ⊚ death t o)

def left (s : Bool) (t : C) (o : Bool) : strand t o ⟶ strand t o :=
  (birth t o ⊚ 𝟙 (strand t o)) ≫ (𝟙 (strand t (!o)) ⊚ cross s (strand t o) (strand t o)) ≫
    (cap t o ⊚ 𝟙 (strand t o))

theorem mirror (t : C) (o : Bool) : right true t o = left true t o := by
  have h := translate_eq (Isotopic.curls t o)
  cases o <;> simp only [Tangle.curlR,Tangle.curlL,Tangle.cupL,Tangle.cupR,Tangle.capL,Tangle.capR,
    stack,beside,wires,leftInv,rightInv,Braiding.left,Braiding.right,assoc,assocInv,positive,creation,contraction] at h
  all_goals
    repeat first | erw [Category.id_comp] at h | erw [Category.comp_id] at h
    unfold right left
    erw [← Category.assoc,← Category.assoc]
    exact h

theorem curl (t : C) (o : Bool) :
    translate (Tangle.curlR (.strand t o)) = right true t o := by
  cases o <;>
    simp only [Tangle.curlR,Tangle.cupR,Tangle.capL,stack,beside,wires,rightInv,
      Braiding.right,assoc,assocInv,positive,creation,contraction]
  all_goals
    repeat first | erw [Category.id_comp] | erw [Category.comp_id]
    unfold right
    erw [← Category.assoc]
    rfl

theorem uncurl (t : C) (o : Bool) :
    translate (Framing.inverseCurl (.strand t o)) = right false t o := by
  cases o <;>
    simp only [Framing.inverseCurl,Tangle.cupR,Tangle.capL,stack,beside,wires,rightInv,
      Braiding.right,assoc,assocInv,negative,creation,contraction]
  all_goals
    repeat first | erw [Category.id_comp] | erw [Category.comp_id]
    unfold right
    erw [← Category.assoc]
    rfl

theorem lower (s : Bool) (t : C) (o : Bool) :
    right s t o = (𝟙 (strand t o) ⊚ cup t o) ≫
      (𝟙 (strand t o) ⊚ cross (!s) (strand t o) (strand t (!o))) ≫
      (death t o ⊚ 𝟙 (strand t o)) := by
  unfold right
  cases o
  · erw [bend_d s _ t true]
    rfl
  erw [bend_d s _ t false]
  rfl

theorem upper (s : Bool) (t : C) (o : Bool) :
    right s t o = (cup t o ⊚ 𝟙 (strand t o)) ≫
      (𝟙 (strand t o) ⊚ cross (!s) (strand t (!o)) (strand t o)) ≫
      (𝟙 (strand t o) ⊚ death t o) := by
  unfold right
  erw [← Category.assoc,bend_u s _ t o,Category.assoc]

theorem unbend_in (t : C) (o : Bool) (f : (1 : Row C) ⟶ strand t (!o) * u) :
    birth t o ≫ (𝟙 (strand t (!o)) ⊚ ((𝟙 (strand t o) ⊚ f) ≫ (death t o ⊚ 𝟙 u))) = f := by
  have h : (birth t o ⊚ 𝟙 (strand t (!o))) ≫ (𝟙 (strand t (!o)) ⊚ death t o) =
      𝟙 (strand t (!o)) := by cases o; exact snake t true; exact snake t false
  erw [← pad_left,← pair_pad,← Category.assoc,Braiding.separate,pad_pair,← pad_mix,Category.assoc,
    pad_right,h,both_id,Category.comp_id]

theorem unbend_out (t : C) (o : Bool) (f : strand t (!o) * u ⟶ (1 : Row C)) :
    (𝟙 (strand t (!o)) ⊚ ((cup t o ⊚ 𝟙 u) ≫ (𝟙 (strand t o) ⊚ f))) ≫ cap t o = f := by
  erw [← pad_left,← pair_pad,Category.assoc,← gather,pad_pair,← pad_mix,← Category.assoc,
    pad_right,other_snake t o,both_id,Category.id_comp]

theorem birth_right (s : Bool) (t : C) (o : Bool) :
    birth t o ≫ (𝟙 (strand t (!o)) ⊚ right (!s) t o) =
      cup t o ≫ cross s (strand t o) (strand t (!o)) := by
  rw [lower,Bool.not_not,← Category.assoc, pad_left]
  exact unbend_in t o _

theorem right_death (s : Bool) (t : C) (o : Bool) :
    (𝟙 (strand t (!o)) ⊚ right (!s) t o) ≫ cap t o =
      cross s (strand t (!o)) (strand t o) ≫ death t o := by
  rw [upper,Bool.not_not,pad_left]
  exact unbend_out t o _

end Turn

end LeanK6.Divisibility.Slabs
end

