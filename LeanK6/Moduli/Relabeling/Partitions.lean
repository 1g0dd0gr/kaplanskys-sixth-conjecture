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

public import LeanK6.Moduli.Relabeling.TreePartition
public import LeanK6.Moduli.Relabeling.Inverse
public import LeanK6.Moduli.Relabeling.Presentation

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

open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open LeanK6.PeriodMaps.Sphere.Geo NormalizedBoundary Orbifold Moduli.Grafted
open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps

variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance high : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance low : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "D" => Moduli.Partitions.cut e d

theorem carries_seam (r : ℕ) [NeZero r] :
    (relabel (permutation e d) r).Carries (Sew.Band.seamCut J) D := by
  intro S x
  rw [← permutes_seam e d]
  exact carries (permutation e d) r _ x

theorem partition_gerbe (r : ℕ) [NeZero r] :
    (relabel (permutation e d) r).Banded J D :=
  (relabel (permutation e d) r).banded J (carries_seam e d r)

theorem partition_lift (r : ℕ) [NeZero r] :
    Universal.UniqueLift ((relabel (permutation e d) r).projectMap J) :=
  (partition_gerbe e d r).unique_lift

theorem every_branch (r : ℕ) [NeZero r] (B : Cut m) :
    (relabel (permutation rfl (Moduli.Partitions.gluePartition B)) r).Banded
      (boundaryJoin rfl (Moduli.Partitions.gluePartition B)) B := by
  let p := Moduli.Partitions.gluePartition B
  have w := partition_gerbe rfl p r
  exact (congrArg ((relabel (permutation rfl p) r).Banded (boundaryJoin rfl p))
    (Moduli.Partitions.cut_glue B)) ▸ w

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
