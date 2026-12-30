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

public import LeanK6.LinkInvariants.Braiding.Laws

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

@[reassoc] theorem parallel_lr (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊚ 𝟙 c) ≫ (𝟙 b ⊚ g) = f ⊚ g := by rw [both_comp,Category.comp_id,Category.id_comp]

@[reassoc] theorem parallel_rl (f : a ⟶ b) (g : c ⟶ d) :
    (𝟙 a ⊚ g) ≫ (f ⊚ 𝟙 d) = f ⊚ g := by rw [both_comp,Category.id_comp,Category.comp_id]

@[reassoc] theorem interchange (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊚ 𝟙 c) ≫ (𝟙 b ⊚ g) = (𝟙 a ⊚ g) ≫ (f ⊚ 𝟙 d) := by
  rw [parallel_lr,parallel_rl]

@[reassoc] theorem pad_left (u : Row C) (f : a ⟶ b) (g : b ⟶ c) :
    (𝟙 u ⊚ f) ≫ (𝟙 u ⊚ g) = 𝟙 u ⊚ (f ≫ g) := by rw [both_comp,Category.id_comp]

@[reassoc] theorem pad_right (f : a ⟶ b) (g : b ⟶ c) (u : Row C) :
    (f ⊚ 𝟙 u) ≫ (g ⊚ 𝟙 u) = (f ≫ g) ⊚ 𝟙 u := by rw [both_comp,Category.id_comp]

theorem pad_pair (f : a ⟶ b) (u v : Row C) :
    f ⊚ 𝟙 (u*v) = (f ⊚ 𝟙 u) ⊚ 𝟙 v := by rw [both_assoc,both_id]

theorem pair_pad (u v : Row C) (f : a ⟶ b) :
    𝟙 (u*v) ⊚ f = 𝟙 u ⊚ 𝟙 v ⊚ f := by rw [← both_assoc,both_id]

theorem pad_mix (u : Row C) (f : a ⟶ b) (v : Row C) :
    (𝟙 u ⊚ f) ⊚ 𝟙 v = 𝟙 u ⊚ f ⊚ 𝟙 v := both_assoc _ _ _

@[reassoc] theorem remove_cross {s : Bool} {f : a ⟶ b*c} {g : a ⟶ c*b}
    (h : f ≫ cross s b c = g) : g ≫ cross (!s) c b = f := by
  rw [←h,Category.assoc,cancel,Category.comp_id]

@[reassoc] theorem undo_cross (s : Bool) (a b : Row C) :
    cross (!s) a b ≫ cross s b a = 𝟙 (a*b) := by simpa using cancel (!s) a b

theorem separate (f : (1 : Row C) ⟶ a) (g : (1 : Row C) ⟶ b) :
    f ≫ (𝟙 a ⊚ g) = g ≫ (f ⊚ 𝟙 b) := by
  have h := interchange f g
  rw [both_nil,nil_both] at h
  exact h

theorem gather (f : a ⟶ (1 : Row C)) (g : b ⟶ (1 : Row C)) :
    (f ⊚ 𝟙 b) ≫ g = (𝟙 a ⊚ g) ≫ f := by
  have h := interchange f g
  rw [both_nil,nil_both] at h
  exact h

end LeanK6.Divisibility.Braiding
end
