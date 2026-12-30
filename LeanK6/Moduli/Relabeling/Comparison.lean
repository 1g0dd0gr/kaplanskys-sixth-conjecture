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

public import LeanK6.Moduli.Relabeling.Presentation
public import LeanK6.Moduli.Relabeling.Subcategory
public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Comparison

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

open SiteCover RootSpace Orbifold Moduli.Grafted LeanK6.PeriodMaps
local notation "O" => complexPoint

namespace Banded
variable {F J} (G : F.Banded J D)
variable [hF : ∀ Z : Site, (F.lift Z).IsEquivalence]

def atPair (x : Pair t s r) : Branch D r O :=
  ⟨(F.glue J O).obj (input x), (fixed_vanishes D _).mpr (G.presents.vanishes (input x))⟩

def comparison : Orbifold.Action.Chart (normalized J Fact.out Fact.out r) ≌ Branch D r O :=
  transportBoundary J (F.branchEquivalence G.fixed_iff O)

def arrow (x y : Pair t s r) :
    (G.atPair x ⟶ G.atPair y) ≃ (chartN J x ⟶ chartN J y) :=
  (G.comparison.fullyFaithfulFunctor.homEquiv (X := chartN J x) (Y := chartN J y)).symm

theorem arrow_reindex {x y : Pair t s r} (u : output J x ⟶ output J y) :
    G.arrow x y ((F.lift O).map u) = normalizedArrow J x y (lineArrow J u) :=
  Subtype.ext ((arrowEquiv_apply J (F.branchEquivalence G.fixed_iff O) u).trans
    (normalizedArrow_apply J u).symm)

theorem arrow_map {x y : Pair t s r} (u : input x ⟶ input y) :
    (G.arrow x y ((F.glue J O).map u)).val = (rotations J r).clutch (charge u) :=
  (congrArg Subtype.val (G.arrow_reindex ((project J r O).map u))).trans
    ((normalizedArrow_apply J _).trans (classify_map J u))

theorem arrow_onto (x y : Pair t s r) :
    Function.Surjective (fun u : input x ⟶ input y => G.arrow x y ((F.glue J O).map u)) :=
  (G.arrow x y).surjective.comp (G.complex_onto (input x) (input y))

end Banded
end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
