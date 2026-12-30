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

public import LeanK6.Moduli.Relabeling.Banded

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

open NormalizedBoundary LeanK6.PeriodMaps.Spheres
open Gerbe

namespace Action

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
variable (F : Action n r) (J : Join t s n a)
variable {X X' : On t r S} {Y Y' : On s r S}
variable {D : Cut n}
local notation "P" => project J r S
local notation "Q" => F.glue J S

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open NormalizedBoundary.Universal

abbrev projectMap : Universal.source t s r ⟶ (roots n r).diagram := joinMap J r ≫ F.strong

namespace Banded
variable {F J} (G : F.Banded J D)

include G in
theorem presents : PresentsBranch (F.projectMap J) D where
  vanishes {S} z := (fixed_vanishes _ _).mp (G.glue_fixed z.1 z.2)
  covers i := by
    let W := Model.obj r i D
    have w : Fixed D W := (fixed_vanishes _ _).mpr (Model.vanishing r i D)
    refine ⟨F.image J W,(G.objects W).mp w,?_⟩
    rintro T f ⟨x,y,u⟩
    exact ⟨(x,y),u⟩
  connected {S} x y u := by
    let v : (F.glue J S).obj (x.1,x.2) ⟶ (F.glue J S).obj (y.1,y.2) := u
    refine ⟨F.lifts J v,G.morphisms v,?_⟩
    rintro T f ⟨p,q,_⟩
    exact ⟨p ×ₘ q⟩

include G in
theorem unique_lift : UniqueLift (F.projectMap J) :=
  (G.presents).unique

def branchSystem : Universal.System (F.projectMap J) :=
  fixedSystem _ D (G.presents).vanishes

def normalizedMap : Universal.source t s r ⟶ NormalizedBoundary.diagram n r :=
  (G.branchSystem).lift

def factor : G.normalizedMap ≫ NormalizedBoundary.forget n r ≅ F.projectMap J :=
  (G.branchSystem).factor

include G in
theorem component (L : Universal.source t s r ⟶ NormalizedBoundary.diagram n r)
    (l : L ≫ NormalizedBoundary.forget n r ≅ F.projectMap J) (X : On t r S) (Y : On s r S) :
    (Universal.send L (S:=S) (X,Y)).components = Normalization.Components.oneAt S.unop D :=
  (G.unique_lift).same l (G.factor) (S:=S) (X,Y)

end Banded
end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
