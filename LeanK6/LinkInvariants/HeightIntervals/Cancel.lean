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

public import LeanK6.LinkInvariants.HeightIntervals.Turn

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

theorem left_lowered (s : Bool) (t : C) (o : Bool) :
    left s t o = (𝟙 (strand t o) ⊚ birth t o) ≫
      (cross (!s) (strand t o) (strand t (!o)) ⊚ 𝟙 (strand t o)) ≫
      (cap t o ⊚ 𝟙 (strand t o)) := by
  unfold left
  cases o
  · erw [← Category.assoc,bend_v s _ t true,Category.assoc]
    rfl
  erw [← Category.assoc,bend_v s _ t false,Category.assoc]
  rfl

theorem left_raised (s : Bool) (t : C) (o : Bool) :
    left s t o = (birth t o ⊚ 𝟙 (strand t o)) ≫
      (cross (!s) (strand t (!o)) (strand t o) ⊚ 𝟙 (strand t o)) ≫
      (𝟙 (strand t o) ⊚ cap t o) := by
  unfold left
  erw [bend_e s _ t o]

theorem rl (s : Bool) (t : C) (o : Bool) :
    right (!s) t o ≫ left s t o = 𝟙 (strand t o) := by
  let X := strand t o
  let N := strand t (!o)
  have step : right (!s) t o ≫ (𝟙 X ⊚ birth t o) =
      (𝟙 X ⊚ birth t o) ≫ ((right (!s) t o ⊚ 𝟙 N) ⊚ 𝟙 X) := by
    have h := interchange (right (!s) t o) (birth t o)
    rw [both_nil] at h
    erw [← pad_pair]
    exact h
  rw [left_lowered,← Category.assoc,step,Category.assoc,← Category.assoc _ _ (cap t o ⊚ 𝟙 X)]
  erw [pad_right,natural,← pad_right,Category.assoc,pad_right,right_death,
    pad_right,← Category.assoc,undo_cross,Category.id_comp]
  cases o
  · exact other_snake t true
  exact other_snake t false

theorem lr (s : Bool) (t : C) (o : Bool) :
    left s t o ≫ right (!s) t o = 𝟙 (strand t o) := by
  let X := strand t o
  let N := strand t (!o)
  have step : (𝟙 X ⊚ cap t o) ≫ right (!s) t o =
      ((right (!s) t o ⊚ 𝟙 N) ⊚ 𝟙 X) ≫ (𝟙 X ⊚ cap t o) := by
    have h := interchange (right (!s) t o) (cap t o)
    rw [both_nil] at h
    erw [← pad_pair]
    exact h.symm
  rw [left_raised,Category.assoc,Category.assoc,step]
  erw [← Category.assoc (cross (!s) _ _ ⊚ 𝟙 _),pad_right,← natural,← pad_right,
    ← Category.assoc,← Category.assoc,pad_right,birth_right,pad_right,Category.assoc,
    cancel,Category.comp_id]
  exact snake t o

theorem cancel (s : Bool) (t : C) (o : Bool) :
    right s t o ≫ right (!s) t o = 𝟙 (strand t o) := by
  cases s
  · exact (congrArg (right false t o ≫ ·) (mirror t o)).trans (rl true t o)
  exact (congrArg (· ≫ right false t o) (mirror t o)).trans (lr true t o)

theorem via_cup (s : Bool) (t : C) (o : Bool) :
    cup t o ≫ (𝟙 (strand t o) ⊚ right (!s) t (!o)) =
      birth t o ≫ cross s (strand t (!o)) (strand t o) := by
  cases o
  · exact birth_right s t true
  exact birth_right s t false

theorem via_cap (s : Bool) (t : C) (o : Bool) :
    (𝟙 (strand t o) ⊚ right (!s) t (!o)) ≫ death t o =
      cross s (strand t o) (strand t (!o)) ≫ cap t o := by
  cases o
  · exact right_death s t true
  exact right_death s t false

end Turn

end LeanK6.Divisibility.Slabs
end

