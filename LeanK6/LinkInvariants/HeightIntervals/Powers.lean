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

public import LeanK6.LinkInvariants.HeightIntervals.Cancel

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

theorem slide_cup (s : Bool) (t : C) (o : Bool) :
    cup t o ≫ (right s t o ⊚ 𝟙 (strand t (!o))) =
      cup t o ≫ (𝟙 (strand t o) ⊚ right s t (!o)) := by
  have h := via_cup (!s) t o
  rw [Bool.not_not] at h
  rw [h,← Category.comp_id (cup t o ≫ _),← Braiding.cancel s _ _,← Category.assoc,Category.assoc
    (cup t o), natural,← Category.assoc,← birth_right,Category.assoc (birth t o),both_comp,
    show right (!s) t o ≫ right s t o = 𝟙 _ by simpa using cancel (!s) t o,
    Category.id_comp,both_id,Category.comp_id]

theorem slide_cap (s : Bool) (t : C) (o : Bool) :
    (right s t (!o) ⊚ 𝟙 (strand t o)) ≫ cap t o =
      (𝟙 (strand t (!o)) ⊚ right s t o) ≫ cap t o := by
  have h := right_death (!s) t o
  rw [Bool.not_not] at h
  rw [h,← Category.id_comp ((_ ⊚ _) ≫ cap t o),← undo_cross s _ _, Category.assoc,
    ← Category.assoc (cross s _ _),← natural,Category.assoc,← via_cap,
    ← Category.assoc (_ ⊚ _),both_comp,cancel,Category.id_comp,both_id,Category.id_comp]

def power (t : C) (o : Bool) (n : ℤ) : strand t o ⟶ strand t o :=
  translate (curlWord (.strand t o) (curlSigns n))

@[simp] theorem zero (t : C) (o : Bool) : power t o 0 = 𝟙 _ := wires _

def weight (s : Bool) : ℤ := if s then 1 else -1

theorem step_pos (t : C) (o : Bool) (n : ℕ) :
    power t o (Int.ofNat (n+1)) = right true t o ≫ power t o (Int.ofNat n) := by
  simp only [power,curlSigns,List.replicate_succ,curlWord,stack,curl]

theorem step_neg (t : C) (o : Bool) (n : ℕ) :
    power t o (Int.negSucc (n+1)) = right false t o ≫ power t o (Int.negSucc n) := by
  simp only [power,curlSigns,List.replicate_succ,curlWord,stack,uncurl]

theorem one (s : Bool) (t : C) (o : Bool) : power t o (weight s) = right s t o := by
  cases s
  · change power t o (Int.negSucc 0) = _
    simp only [power,curlSigns,List.replicate_succ,List.replicate_zero,curlWord,stack,uncurl,wires,
      Category.comp_id]
  change power t o (Int.ofNat (0+1)) = _
  rw [step_pos]
  exact (congrArg (right true t o ≫ ·) (zero t o)).trans (Category.comp_id _)

theorem step (s : Bool) (t : C) (o : Bool) (n : ℤ) :
    right s t o ≫ power t o n = power t o (weight s + n) := by
  cases s <;> cases n with
  | ofNat n =>
    first
    | exact (step_pos t o n).symm.trans (congrArg _ (by unfold weight; simp; omega))
    | cases n with
      | zero => exact (congrArg (right false t o ≫ ·) (zero t o)).trans ((Category.comp_id _).trans
          ((one false t o).symm.trans (congrArg _ (Int.add_zero _).symm)))
      | succ n =>
        rw [step_pos,← Category.assoc,show right false t o ≫ right true t o = 𝟙 _ from
          cancel false t o,Category.id_comp]
        congr 1
        simp [weight]
  | negSucc n =>
    first
    | exact (step_neg t o n).symm.trans (congrArg _ (by unfold weight; simp; omega))
    | cases n with
      | zero =>
        change right true t o ≫ power t o (weight false) = _
        rw [one,show right true t o ≫ right false t o = 𝟙 _ from cancel true t o,
          show weight true + Int.negSucc 0 = 0 by rfl,zero]
      | succ n =>
        rw [step_neg,← Category.assoc,show right true t o ≫ right false t o = 𝟙 _ from
          cancel true t o,Category.id_comp]
        congr 1


theorem from_word (t : C) (o : Bool) (l : List Bool) (n : ℤ) :
    translate (curlWord (.strand t o) l) ≫ power t o n = power t o (winding l + n) := by
  induction l with
  | nil =>
    rw [curlWord,wires,Category.id_comp,show winding [] = 0 by rfl,zero_add]
  | cons s l ih =>
    have h : winding (s :: l) = weight s + winding l := by simp [winding,weight]
    rw [h,add_assoc]
    cases s
    · rw [curlWord,stack,uncurl,Category.assoc,ih,step]
    rw [curlWord,stack,curl,Category.assoc,ih,step]

@[reassoc] theorem add (t : C) (o : Bool) (m n : ℤ) :
    power t o m ≫ power t o n = power t o (m+n) := by
  have e := from_word t o (curlSigns m) n
  rw [curlSigns_winding] at e
  exact e

end Turn

end LeanK6.Divisibility.Slabs
end

