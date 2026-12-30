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
public import LeanK6.Moduli.RootStacks.Transfer.Branch
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchResult
public import LeanK6.Moduli.RootStacks.Permutations.Comparison
public import LeanK6.Moduli.RootStacks.IteratedMaps.Axis

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootTransfer
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal


open CategoryTheory Orbifold Uniformization
open scoped CategoryTheory.Prod
open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Algebraic Algebraic.Fibered RootSpace RootComparison.Etale
open Moduli Moduli.RootCurve RootForms

open Clutching CategoryTheory.Functor

variable {t s n a : ℕ} (r : ℕ) [NeZero r]
    (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

include hs hn in
theorem left : Axis ht (rootClutch J r).induced := by
  let : Fact (2 ≤ t) := ⟨ht⟩
  let : Fact (2 ≤ s) := ⟨hs⟩
  let : Fact (2 ≤ n) := ⟨hn⟩
  intro d e γ E h b
  exact parameter (kahlerMap J r) (Clutching.toRoots s r) (rootClutch J r).induced
    (Clutching.square J r).hom γ E h b

def swapSquare [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] :
    family (PositiveFormStack.swap (kahlerMap J r)) ⋙ (Clutching.toRoots n r).functor ≅
      ((Clutching.toRoots s r).functor.prod (Clutching.toRoots t r).functor) ⋙ reverse J r :=
  isoWhiskerRight (PositiveFormStack.swapIso (kahlerMap J r)) (Clutching.toRoots n r).functor ≪≫
    isoWhiskerLeft ((CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _))
      (Clutching.square J r)

include ht hn in
theorem right : Axis hs (reverse J r) := by
  let : Fact (2 ≤ t) := ⟨ht⟩
  let : Fact (2 ≤ s) := ⟨hs⟩
  let : Fact (2 ≤ n) := ⟨hn⟩
  intro d e γ E h b
  exact parameter (PositiveFormStack.swap (kahlerMap J r)) (Clutching.toRoots t r) (reverse J r)
    (swapSquare r J).hom γ E h b

end LeanK6.Divisibility.RootTransfer
end
