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

public import LeanK6.LinkInvariants.Braiding.Twist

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

theorem pass_back (s : Bool) (x y z : Row C) :
    (𝟙 x ⊚ cross (!s) z y) = (cross s x z ⊚ 𝟙 y) ≫ cross (!s) z (x*y) := by
  erw [cross_right,← Category.assoc,pad_right,cancel,both_id,Category.id_comp]

theorem pass_front (s : Bool) (x y z : Row C) :
    (𝟙 x ⊚ cross s y z) = cross s (x*y) z ≫ (cross (!s) z x ⊚ 𝟙 y) := by
  erw [cross_left,Category.assoc,pad_right,cancel,both_id,Category.comp_id]

theorem return_wire (s : Bool) (x z : Row C) (f : x*a ⟶ x*b) :
    (𝟙 x ⊚ cross (!s) z a) ≫ (f ⊚ 𝟙 z) ≫ (𝟙 x ⊚ cross s b z) =
      (cross s x z ⊚ 𝟙 a) ≫ (𝟙 z ⊚ f) ≫ (cross (!s) z x ⊚ 𝟙 b) := by
  erw [pass_back, pass_front s x b z, Category.assoc, ← Category.assoc (cross (!s) _ _),
    ← natural, Category.assoc, undo_cross_assoc]

theorem switch_side (t : C) (g : pos t*a ⟶ pos t*b) :
    traceR t (cross true a (pos t) ≫ g ≫ cross false (pos t) b) =
      traceL t ((twist false t ⊚ 𝟙 a) ≫ g ≫ (twist true t ⊚ 𝟙 b)) := by
  unfold traceR traceL
  erw [← pad_right,← pad_right,Category.assoc,Category.assoc,← Category.assoc,
    bend_u true a t true,Category.assoc,bend_d false b t false]
  erw [← Category.assoc (g ⊚ 𝟙 (neg t)),← Category.assoc _ ((g ⊚ 𝟙 _) ≫ _),
    return_wire true (pos t) (neg t) g]
  erw [Category.assoc, Category.assoc,← Category.assoc, pad_right,← cup_twist true t,
    pad_right,← twist_cap false t]
  erw [← pad_right,← pad_right,Category.assoc,pad_mix,pad_mix,
    pad_left_assoc (neg t) g _,pad_left_assoc]
  rfl

theorem left_to_right (t : C) (g : pos t*a ⟶ pos t*b) :
    traceL t g =
      traceR t (cross true a (pos t) ≫ (twist true t ⊚ 𝟙 a) ≫ g ≫
        cross false (pos t) b ≫ (𝟙 b ⊚ twist false t)) := by
  have h := switch_side t ((twist true t ⊚ 𝟙 a) ≫ g ≫ (twist false t ⊚ 𝟙 b))
  simp only [Category.assoc] at h
  erw [natural] at h
  erw [← Category.assoc (twist false t ⊚ 𝟙 a),pad_right,twist_cancel false t,both_id,
    Category.id_comp,pad_right,twist_cancel false t,both_id,Category.comp_id] at h
  exact h.symm

end LeanK6.Divisibility.Braiding
end
