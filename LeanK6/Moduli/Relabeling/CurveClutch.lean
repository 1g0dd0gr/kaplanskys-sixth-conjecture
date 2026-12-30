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

public import LeanK6.Moduli.Relabeling.CurveMarking
public import LeanK6.Moduli.Relabeling.TreePartition
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeArrows
public import LeanK6.Moduli.MarkedSpheres.PartitionLoops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold
open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open Moduli.Grafted Moduli.Partitions

variable [NeZero r]
local notation "O" => complexPoint

section Join

variable {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ m)] (J : Join t s m a)

theorem output_curve (x : Pair t s r) :
    (curve (m:=m) (r:=r) (Gerbe.output J x)).base = forget (clutchPoint J Fact.out x).val :=
  (Gerbe.glued J x).realize.eq.symm.trans (Gerbe.glued J x).room.iso.eq

end Join

variable {n : ℕ} [Fact (2 ≤ m)] (e : m + 1 = n) (d : Partition n)

local instance bigFact : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallFact : Fact (2 ≤ small e d) := ⟨small_two e d⟩

def partitionPoint (x : Sources e d r) : Section (roots m r) O :=
  ((relabel (permutation e d) r).lift O).obj (Gerbe.output (boundaryJoin e d) x)

theorem partition_curve (x : Sources e d r) :
    (curve (m:=m) (r:=r) (partitionPoint e d x)).base =
      forget (markHomeo e d r (clutchPoint (boundaryJoin e d) (small_two e d) x)).val :=
  curve_marking (position e d).braid _ _ (output_curve (boundaryJoin e d) x)

def partitionIso (x : Sources e d r) :
    RootCurve.fromStable (markHomeo e d r
      (clutchPoint (boundaryJoin e d) (small_two e d) x)).val ≅
      curve (m:=m) (r:=r) (partitionPoint e d x) :=
  markingIso (position e d).braid _ _ (output_curve (boundaryJoin e d) x)

def reindexIso (x : Sources e d r) :
    RootCurve.fromStable
      (((reindexMap e d r).base.obj (Gerbe.chartD (boundaryJoin e d) x)).val.val) ≅
      curve (m:=m) (r:=r) (partitionPoint e d x) :=
  partitionIso e d x

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

