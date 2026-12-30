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

theorem trace_before (t : C) (f : a ⟶ b) (g : b * pos t ⟶ c * pos t) :
    f ≫ traceR t g = traceR t ((f ⊚ 𝟙 (pos t)) ≫ g) := by
  have h := interchange f (cup t true)
  rw [both_nil] at h
  unfold traceR
  erw [← Category.assoc,h,Category.assoc,← pad_right,pad_pair f,Category.assoc]
  rfl

theorem trace_after (t : C) (f : a * pos t ⟶ b * pos t) (g : b ⟶ c) :
    traceR t f ≫ g = traceR t (f ≫ (g ⊚ 𝟙 (pos t))) := by
  have h := interchange g (cap t false)
  rw [both_nil] at h
  unfold traceR
  erw [Category.assoc,Category.assoc,← h,← pad_right,pad_pair g,Category.assoc]
  rfl

theorem trace_pad (t : C) (x : Row C) (f : a * pos t ⟶ b * pos t) :
    𝟙 x ⊚ traceR t f = traceR (a := x*a) (b := x*b) t (𝟙 x ⊚ f) := by
  unfold traceR
  erw [← pad_left,← pad_left,← pair_pad,← pair_pad,← pad_mix]

end LeanK6.Divisibility.Braiding
end
