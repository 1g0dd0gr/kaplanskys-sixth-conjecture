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

public import LeanK6.LinkInvariants.Braiding.Translate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

variable {a b c d u v w x y z : Row C}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem over_right (x y z : Row C) :
    cross true x (y*z) = (cross true x y ⊚ 𝟙 z) ≫ (𝟙 y ⊚ cross true x z) := by
  rw [← flatten_obj x,← flatten_obj y,← flatten_obj z]
  have h := translate_eq (Isotopic.over_right (obj x) (obj y) (obj z))
  simp only [stack, beside, positive, assoc, assocInv, wires] at h
  erw [Category.id_comp, Category.comp_id, Category.comp_id] at h
  exact h

theorem over_left (x y z : Row C) :
    cross true (x*y) z = (𝟙 x ⊚ cross true y z) ≫ (cross true x z ⊚ 𝟙 y) := by
  rw [← flatten_obj x,← flatten_obj y,← flatten_obj z]
  have h := translate_eq (Isotopic.over_left (obj x) (obj y) (obj z))
  simp only [stack, beside, positive, assoc, assocInv, wires] at h
  erw [Category.id_comp, Category.comp_id, Category.comp_id] at h
  exact h

theorem inverse_cross {s : Bool} {f : y*x ⟶ x*y}
    (h : cross s x y ≫ f = 𝟙 (x*y)) : cross (!s) y x = f := by
  have e := congrArg (cross (!s) y x ≫ ·) h
  have t : cross (!s) y x ≫ cross s x y = 𝟙 (y*x) := by simpa using cancel (!s) y x
  rw [← Category.assoc,t,Category.id_comp,Category.comp_id] at e
  exact e.symm

theorem cross_right (s : Bool) (x y z : Row C) :
    cross s x (y*z) = (cross s x y ⊚ 𝟙 z) ≫ (𝟙 y ⊚ cross s x z) := by
  cases s
  · apply inverse_cross (s := true)
    rw [over_left,Category.assoc,← Category.assoc (cross true y x ⊚ 𝟙 z),both_comp]
    have h := cancel true y x
    have k := cancel true z x
    erw [h,Category.id_comp,both_id,Category.id_comp,both_comp,Category.id_comp,k,both_id]
    rfl
  · exact over_right x y z

theorem cross_left (s : Bool) (x y z : Row C) :
    cross s (x*y) z = (𝟙 x ⊚ cross s y z) ≫ (cross s x z ⊚ 𝟙 y) := by
  cases s
  · apply inverse_cross (s := true)
    rw [over_right,Category.assoc,← Category.assoc (𝟙 x ⊚ cross true z y),both_comp]
    have h := cancel true z y
    have k := cancel true z x
    erw [h,Category.id_comp,both_id,Category.id_comp,both_comp,k,Category.id_comp,both_id]
    rfl
  · exact over_left x y z

theorem snake (t : C) (o : Bool) :
    (cup t o ⊚ 𝟙 (strand t o)) ≫ (𝟙 (strand t o) ⊚ cap t o) = 𝟙 (strand t o) := by
  have h := translate_eq (Isotopic.straighten t o)
  simp only [stack,beside,wires,creation,contraction,leftInv,right,assoc,
    Category.id_comp] at h
  erw [Category.comp_id,Category.comp_id] at h
  exact h

theorem other_snake (t : C) (o : Bool) :
    (𝟙 (strand t (!o)) ⊚ cup t o) ≫ (cap t o ⊚ 𝟙 (strand t (!o))) =
      𝟙 (strand t (!o)) := by
  have h := translate_eq (Isotopic.straighten' t o)
  simp only [stack,beside,wires,creation,contraction,rightInv,left,assocInv,
    Category.id_comp] at h
  erw [Category.comp_id,Category.comp_id] at h
  exact h

end LeanK6.Divisibility.Braiding
end
