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

public import LeanK6.Moduli.Relabeling.LiftFunctor
public import LeanK6.Moduli.Relabeling.Branch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open NormalizedBoundary
variable {D E : Cut m}
variable {W W' : Section (roots m r) S}

namespace Action
variable (F : Action m r)

def Carries (D E : Cut m) : Prop :=
  ∀ {S : Site} (x : Framed m r S), ZeroAt D x ↔ ZeroAt E ((F.app S).obj x)

theorem vanishing_iff (h : F.Carries D E) (W : Section (roots m r) S) :
    Universal.Vanishes D W ↔ Universal.Vanishes E ((F.lift S).obj W) := by
  constructor
  · intro p T f l
    let x := F.rule.selected W W f l
    exact (zero_transfer x.iso E).mpr ((h _).mp (p f (F.rule.left W W f l)))
  intro p
  apply vanishes_of_cover ((F.lift S).obj W).domain ((F.lift S).obj W).cover
  intro T f k l
  let x := F.rule.selected W W f l
  exact (h _).mpr ((zero_transfer x.iso E).mp (p f l))

theorem fixed_iff (h : F.Carries D E) (W : Section (roots m r) S) :
    Fixed D W ↔ Fixed E ((F.lift S).obj W) := by
  rw [fixed_vanishes,fixed_vanishes,F.vanishing_iff h]

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
