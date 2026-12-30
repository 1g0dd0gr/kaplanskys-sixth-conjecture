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

public import LeanK6.LinkInvariants.Braiding.Loop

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

def Gate (h : x ⟶ y) : Prop :=
  ∀ ⦃w a b : Row C⦄ ⦃f : a ⟶ x*w*b⦄, State (x*w) f →
    State (y*w) (b:=b) (f ≫ (h ⊚ 𝟙 (w*b)))

namespace Gate

theorem wire (x : Row C) : Gate (𝟙 x) := by
  intro w a b f hf
  erw [both_id,Category.comp_id]
  exact hf

theorem thenDo {f : x ⟶ y} {g : y ⟶ z} (hf : Gate f) (hg : Gate g) : Gate (f ≫ g) := by
  intro w a b k hk
  erw [← pad_right,← Category.assoc]
  exact hg (hf hk)

theorem back {f : x ⟶ y} (hf : Gate f) (z : Row C) : Gate (f ⊚ 𝟙 z) := by
  intro w a b k hk
  rw [← pad_pair]
  exact hf (w:=z*w) (b:=b) hk

theorem pos_front {f : x ⟶ y} (hf : Gate f) (t : C) : Gate (𝟙 (pos t) ⊚ f) := by
  intro w a b k hk
  apply (state_pos t (y*w) (b:=b) _).mpr
  have h := hf (w:=w) (b:=b*pos t) ((state_pos t (x*w) (b:=b) k).mp hk)
  unfold takePos at *
  erw [pad_mix,Category.assoc,natural,← Category.assoc,both_assoc,both_id]
  exact h

theorem neg_front {f : x ⟶ y} (hf : Gate f) (t : C) : Gate (𝟙 (neg t) ⊚ f) := by
  intro w a b k hk
  apply (state_neg t (y*w) (b:=b) _).mpr
  erw [pad_mix,neg_post t (b:=x*w*b) k]
  exact hf (w:=w) (b:=b) ((state_neg t (x*w) (b:=b) k).mp hk)

theorem front {f : x ⟶ y} (hf : Gate f) (z : Row C) : Gate (𝟙 z ⊚ f) := by
  induction z using rows with
  | empty => erw [nil_both]; exact hf
  | cons t o z ih =>
    rw [pair_pad]
    cases o
    · exact ih.neg_front t
    · exact ih.pos_front t

theorem pair {f : x ⟶ y} {g : u ⟶ v} (hf : Gate f) (hg : Gate g) : Gate (f ⊚ g) := by
  rw [← parallel_lr]
  exact (hf.back u).thenDo (hg.front y)

theorem on_pos {t : C} {f : pos t ⟶ pos t} (hf : Traced f) : Gate f := by
  intro w a b k hk
  have h := (state_pos t w k).mp hk
  apply (state_pos t w _).mpr
  unfold takePos at *
  erw [Category.assoc,natural,← Category.assoc,pair_pad]
  exact h.post (hf.front hk.up.2)

end Gate

end LeanK6.Divisibility.Braiding
end
