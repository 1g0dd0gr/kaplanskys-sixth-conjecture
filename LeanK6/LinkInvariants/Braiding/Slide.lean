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

public import LeanK6.LinkInvariants.Braiding.Curls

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

theorem bend_e (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (𝟙 (strand t (!o)) ⊚ cross s x (strand t o)) ≫ (cap t o ⊚ 𝟙 x) =
      (cross (!s) (strand t (!o)) x ⊚ 𝟙 (strand t o)) ≫ (𝟙 x ⊚ cap t o) := by
  erw [← cross_cap s x t o,← Category.assoc,pad_right, undo_cross,both_id,Category.id_comp]

theorem bend_d (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (cross s (strand t (!o)) x ⊚ 𝟙 (strand t o)) ≫ (𝟙 x ⊚ cap t o) =
      (𝟙 (strand t (!o)) ⊚ cross (!s) x (strand t o)) ≫ (cap t o ⊚ 𝟙 x) := by
  erw [← cap_cross s x t o,← Category.assoc,pad_left, undo_cross,both_id,Category.id_comp]

theorem bend_u (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (𝟙 x ⊚ cup t o) ≫ (cross s x (strand t o) ⊚ 𝟙 (strand t (!o))) =
      (cup t o ⊚ 𝟙 x) ≫ (𝟙 (strand t o) ⊚ cross (!s) (strand t (!o)) x) := by
  erw [← cup_cross s x t o,Category.assoc,Category.assoc,pad_left,cancel,both_id,Category.comp_id]

theorem bend_v (s : Bool) (x : Row C) (t : C) (o : Bool) :
    (cup t o ⊚ 𝟙 x) ≫ (𝟙 (strand t o) ⊚ cross s (strand t (!o)) x) =
      (𝟙 x ⊚ cup t o) ≫ (cross (!s) x (strand t o) ⊚ 𝟙 (strand t (!o))) := by
  erw [← cross_cup s x t o,Category.assoc,Category.assoc,pad_right,cancel,both_id,Category.comp_id]

theorem twist_lower (s : Bool) (t : C) :
    twist s t = (𝟙 (pos t) ⊚ cup t true) ≫ (𝟙 (pos t) ⊚ cross (!s) (pos t) (neg t)) ≫
      (cap t false ⊚ 𝟙 (pos t)) := by
  unfold twist traceR
  erw [bend_d s (pos t) t false]
  rfl

theorem twist_upper (s : Bool) (t : C) :
    twist s t = (cup t true ⊚ 𝟙 (pos t)) ≫ (𝟙 (pos t) ⊚ cross (!s) (neg t) (pos t)) ≫
      (𝟙 (pos t) ⊚ cap t false) := by
  unfold twist traceR
  erw [← Category.assoc,bend_u s (pos t) t true,Category.assoc]
  rfl

theorem left_lower (s : Bool) (t : C) :
    twistLeft s t = (𝟙 (pos t) ⊚ cup t false) ≫ (cross (!s) (pos t) (neg t) ⊚ 𝟙 (pos t)) ≫
      (cap t true ⊚ 𝟙 (pos t)) := by
  unfold twistLeft traceL
  erw [← Category.assoc,bend_v s (pos t) t false,Category.assoc]
  rfl

theorem left_upper (s : Bool) (t : C) :
    twistLeft s t = (cup t false ⊚ 𝟙 (pos t)) ≫ (cross (!s) (neg t) (pos t) ⊚ 𝟙 (pos t)) ≫
      (𝟙 (pos t) ⊚ cap t true) := by
  unfold twistLeft traceL
  erw [bend_e s (pos t) t true]
  rfl

end LeanK6.Divisibility.Braiding
end
