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

public import LeanK6.Moduli.Relabeling.LiftBefore
public import LeanK6.Moduli.Relabeling.LiftSolve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable (e : ∀ S : Site, (F.app S).IsEquivalence) (Y : Section (roots m r) S)

def priorSection : Section (roots m r) S where
  domain := F.before Y
  cover := F.before_cover e Y
  obj f h := (F.prior Y f h).obj
  change {T U} f h g := F.solve (e U) (F.prior Y f h).link
    (F.prior Y (g ≫ f) ((F.before Y).downward_closed h g)).link
    g (Y.change f (F.member Y f h) g)
  self {T} f h := by
    have a := F.solved (e T) (F.prior Y f h).link (F.prior Y f h).link
      (𝟙 T) (Y.change f (F.member Y f h) (𝟙 T))
    rw [Y.self] at a ⊢
    exact a.left (Square.self _) (e T)
  cocycle {T U V} f h g k := by
    let i := (F.before Y).downward_closed h g
    let j := (F.before Y).downward_closed i k
    have a := F.solved (e U) (F.prior Y f h).link (F.prior Y (g ≫ f) i).link
      g (Y.change f (F.member Y f h) g)
    have b := F.solved (e V) (F.prior Y (g ≫ f) i).link (F.prior Y (k ≫ g ≫ f) j).link
      k (Y.change (g ≫ f) (F.member Y _ i) k)
    have c := a.comp b
    rw [Y.cocycle] at c
    exact c.left (F.solved (e V) (F.prior Y f h).link (F.prior Y (k ≫ g ≫ f) j).link
      (k ≫ g) (Y.change f (F.member Y f h) (k ≫ g))) (e V)

theorem prior_change (f : T ⟶ S) (h : F.before Y f) (g : U ⟶ T) :
    F.Square (F.prior Y f h).link
      (F.prior Y (g ≫ f) ((F.before Y).downward_closed h g)).link
      g ((F.priorSection e Y).change f h g) (Y.change f (F.member Y f h) g) :=
  F.solved (e U) _ _ g _

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

