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

public import LeanK6.LinkInvariants.HeightIntervals.Powers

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

theorem cup_sum (t : C) (o : Bool) (m n : ℤ) :
    cup t o ≫ (power t o m ⊚ power t (!o) n) =
      cup t o ≫ (𝟙 (strand t o) ⊚ power t (!o) (m+n)) := by
  rw [← curlSigns_winding m]
  generalize curlSigns m = l
  induction l generalizing n with
  | nil => rw [show winding [] = 0 by rfl,zero,zero_add]
  | cons s l ih =>
    have w : winding (s :: l) = weight s + winding l := by simp [winding,weight]
    rw [w,← step,← Category.id_comp (power _ _ n),← both_comp,
      ← Category.assoc,slide_cup,Category.assoc,both_comp,Category.id_comp,step,ih]
    rw [add_left_comm,_root_.add_assoc]

theorem cap_sum (t : C) (o : Bool) (m n : ℤ) :
    (power t (!o) m ⊚ power t o n) ≫ cap t o =
      (𝟙 (strand t (!o)) ⊚ power t o (m+n)) ≫ cap t o := by
  rw [← curlSigns_winding m]
  generalize curlSigns m = l
  induction l generalizing n with
  | nil => rw [show winding [] = 0 by rfl,zero,zero_add]
  | cons s l ih =>
    have w : winding (s :: l) = winding l + weight s := by simp [winding,weight,add_comm]
    rw [w,← add,one,← Category.comp_id (power _ _ n),← both_comp,
      Category.assoc,slide_cap,← Category.assoc,both_comp,Category.comp_id,← one,add,ih]
    rw [_root_.add_assoc,add_comm n]

theorem cup_reverse (s : Bool) (t : C) (o : Bool) (m n : ℤ) :
    cup t o ≫ cross s (strand t o) (strand t (!o)) ≫
      (power t (!o) m ⊚ power t o n) =
    birth t o ≫ (𝟙 (strand t (!o)) ⊚ power t o (weight (!s) + (m+n))) := by
  have e : birth t o ≫ (power t (!o) m ⊚ power t o (weight (!s)+n)) =
      birth t o ≫ (𝟙 (strand t (!o)) ⊚ power t o (m+(weight (!s)+n))) := by
    cases o
    · exact cup_sum t true _ _
    exact cup_sum t false _ _
  rw [← Category.assoc,← birth_right,Category.assoc,both_comp,Category.id_comp,step,e,
    add_left_comm]

theorem cap_reverse (s : Bool) (t : C) (o : Bool) (m n : ℤ) :
    cross s (strand t (!o)) (strand t o) ≫ (power t o m ⊚ power t (!o) n) ≫ death t o =
    (𝟙 (strand t (!o)) ⊚ power t o (weight (!s) + (n+m))) ≫ cap t o := by
  rw [← Category.assoc,← natural,Category.assoc,← right_death,
    ← Category.assoc,both_comp,Category.comp_id,← one,add,cap_sum]
  rw [add_comm m,add_left_comm]

end Turn

end LeanK6.Divisibility.Slabs
end

