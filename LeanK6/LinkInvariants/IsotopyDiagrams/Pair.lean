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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Timeline

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

@[elab_without_expected_type]
def side (f : a ⟶ b) (g : c ⟶ d) : a*c ⟶ b*d :=
  extend 1 c f ≫ extend b 1 g

scoped infixr:85 " ⊛ " => LeanK6.Divisibility.Movies.side

theorem side_id (f : a ⟶ b) (x : Row C) : f ⊛ 𝟙 x = extend 1 x f := by
  erw [side,extend_id,Category.comp_id]

theorem id_side (x : Row C) (f : a ⟶ b) : 𝟙 x ⊛ f = extend x 1 f := by
  erw [side,extend_id,Category.id_comp]

theorem side_both (a b : Row C) : 𝟙 a ⊛ 𝟙 b = 𝟙 (a*b) := by rw [side_id,extend_id];rfl

theorem side_one (f : a ⟶ b) : f ⊛ 𝟙 (1 : Row C) = f := by rw [side_id,extend_one]

theorem one_side (f : a ⟶ b) : 𝟙 (1 : Row C) ⊛ f = f := by rw [id_side,extend_one]

@[reassoc] theorem side_comp (f : a ⟶ b) (g : c ⟶ d) (h : b ⟶ u) (k : d ⟶ v) :
    (f ⊛ g) ≫ (h ⊛ k) = (f ≫ h) ⊛ (g ≫ k) := by
  unfold side
  rw [extend_seq,extend_seq,Category.assoc,← interchange_assoc,Category.assoc]

theorem side_assoc (f : a ⟶ b) (g : c ⟶ d) (h : u ⟶ v) :
    (f ⊛ g) ⊛ h = f ⊛ g ⊛ h := by
  unfold side
  rw [extend_seq,extend_seq,extend_twice,extend_twice,extend_twice,extend_twice,Category.assoc]
  rfl

@[reassoc] theorem pad_left (u : Row C) (f : a ⟶ b) (g : b ⟶ c) :
    (𝟙 u ⊛ f) ≫ (𝟙 u ⊛ g) = 𝟙 u ⊛ (f ≫ g) := by rw [side_comp,Category.id_comp]

@[reassoc] theorem pad_right (f : a ⟶ b) (g : b ⟶ c) (u : Row C) :
    (f ⊛ 𝟙 u) ≫ (g ⊛ 𝟙 u) = (f ≫ g) ⊛ 𝟙 u := by rw [side_comp,Category.id_comp]

@[reassoc] theorem exchange (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊛ 𝟙 c) ≫ (𝟙 b ⊛ g) = (𝟙 a ⊛ g) ≫ (f ⊛ 𝟙 d) := by
  rw [side_id,id_side,side_id,id_side,interchange]

@[reassoc] theorem side_lr (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊛ 𝟙 c) ≫ (𝟙 b ⊛ g) = f ⊛ g := by rw [side_id,id_side];rfl

@[reassoc] theorem side_rl (f : a ⟶ b) (g : c ⟶ d) :
    (𝟙 a ⊛ g) ≫ (f ⊛ 𝟙 d) = f ⊛ g := by rw [← exchange,side_lr]

theorem pad_pair (f : a ⟶ b) (u v : Row C) : f ⊛ 𝟙 (u*v) = (f ⊛ 𝟙 u) ⊛ 𝟙 v :=
  by rw [side_assoc,side_both]

theorem pair_pad (u v : Row C) (f : a ⟶ b) : 𝟙 (u*v) ⊛ f = 𝟙 u ⊛ 𝟙 v ⊛ f :=
  by rw [← side_assoc,side_both]

theorem pad_mix (u : Row C) (f : a ⟶ b) (v : Row C) :
    (𝟙 u ⊛ f) ⊛ 𝟙 v = 𝟙 u ⊛ f ⊛ 𝟙 v := side_assoc _ _ _

theorem separate (f : (1 : Row C) ⟶ a) (g : (1 : Row C) ⟶ b) :
    f ≫ (𝟙 a ⊛ g) = g ≫ (f ⊛ 𝟙 b) := by
  have h := exchange f g
  rw [side_one,one_side] at h
  exact h

theorem gather (f : a ⟶ (1 : Row C)) (g : b ⟶ (1 : Row C)) :
    (f ⊛ 𝟙 b) ≫ g = (𝟙 a ⊛ g) ≫ f := by
  have h := exchange f g
  rw [side_one,one_side] at h
  exact h

end LeanK6.Divisibility.Movies
end

