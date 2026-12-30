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

public import LeanK6.LinkInvariants.Braiding.Slide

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

theorem unbend_in (t : C) (f : (1 : Row C) ⟶ neg t * a) :
    cup t false ≫ (𝟙 (neg t) ⊚ ((𝟙 (pos t) ⊚ f) ≫ (cap t false ⊚ 𝟙 a))) = f := by
  erw [← pad_left,← pair_pad,← Category.assoc,separate,pad_pair,← pad_mix,Category.assoc,
    pad_right,snake t false,both_id,Category.comp_id]

theorem unbend_out (t : C) (f : neg t * a ⟶ (1 : Row C)) :
    (𝟙 (neg t) ⊚ ((cup t true ⊚ 𝟙 a) ≫ (𝟙 (pos t) ⊚ f))) ≫ cap t true = f := by
  erw [← pad_left,← pair_pad,Category.assoc,← gather,pad_pair,← pad_mix,← Category.assoc,
    pad_right,other_snake t true,both_id,Category.id_comp]

theorem cup_twist (s : Bool) (t : C) :
    cup t false ≫ (𝟙 (neg t) ⊚ twist (!s) t) =
      cup t true ≫ cross s (pos t) (neg t) := by
  rw [twist_lower,Bool.not_not,← Category.assoc, pad_left]
  exact unbend_in t _

theorem twist_cap (s : Bool) (t : C) :
    (𝟙 (neg t) ⊚ twist (!s) t) ≫ cap t true =
      cross s (neg t) (pos t) ≫ cap t false := by
  rw [twist_upper,Bool.not_not,pad_left]
  exact unbend_out t _

theorem twist_left (s : Bool) (t : C) :
    twist (!s) t ≫ twistLeft s t = 𝟙 (pos t) := by
  let X := pos t
  let N := neg t
  have step : twist (!s) t ≫ (𝟙 X ⊚ cup t false) =
      (𝟙 X ⊚ cup t false) ≫ ((twist (!s) t ⊚ 𝟙 N) ⊚ 𝟙 X) := by
    have h := interchange (twist (!s) t) (cup t false)
    rw [both_nil] at h
    erw [← pad_pair]
    exact h
  rw [left_lower,← Category.assoc,step,Category.assoc,← Category.assoc _ _ (cap t true ⊚ 𝟙 X)]
  erw [pad_right,natural,← pad_right,Category.assoc,pad_right,twist_cap,
    pad_right,← Category.assoc,undo_cross,Category.id_comp]
  exact other_snake t false

theorem left_twist (s : Bool) (t : C) :
    twistLeft s t ≫ twist (!s) t = 𝟙 (pos t) := by
  let X := pos t
  let N := neg t
  have step : (𝟙 X ⊚ cap t true) ≫ twist (!s) t =
      ((twist (!s) t ⊚ 𝟙 N) ⊚ 𝟙 X) ≫ (𝟙 X ⊚ cap t true) := by
    have h := interchange (twist (!s) t) (cap t true)
    rw [both_nil] at h
    erw [← pad_pair]
    exact h.symm
  rw [left_upper,Category.assoc,Category.assoc,step]
  erw [← Category.assoc (cross (!s) _ _ ⊚ 𝟙 _),pad_right,← natural,← pad_right,
    ← Category.assoc,← Category.assoc,pad_right,cup_twist,pad_right,Category.assoc,
    cancel,Category.comp_id]
  exact snake t true

@[reassoc] theorem twist_cancel (s : Bool) (t : C) :
    twist s t ≫ twist (!s) t = 𝟙 (pos t) := by
  cases s
  · exact (congrArg (twist false t ≫ ·) (curls t)).trans (twist_left true t)
  · exact (congrArg (· ≫ twist false t) (curls t)).trans (left_twist true t)

end LeanK6.Divisibility.Braiding
end
