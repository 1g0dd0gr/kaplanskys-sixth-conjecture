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

public import LeanK6.Moduli.Relabeling.CurveInertia
public import LeanK6.Moduli.MarkedSpheres.Equivalent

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

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

section Join

variable {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s m a)

def source (r : ℕ) [NeZero r] :
    Orbifold.Action.Chart (normalized J Fact.out Fact.out r) ⥤ Section (roots m r) O :=
  Gerbe.fromChart J r ⋙ NormalizedBoundary.Branch.inclusion (Sew.Band.seamCut J) r O ⋙
    NormalizedBoundary.over m r O

theorem chart_image {x y : Orbifold.Action.Chart (normalized J Fact.out Fact.out r)}
    (u : x ⟶ y) :
    (normalization J Fact.out Fact.out r).base.map u =
      Gerbe.ambientArrow J x.val y.val ((source J r).map u) := by
  let a : Gerbe.output J x.val ⟶ Gerbe.output J y.val := (source J r).map u
  have p : Gerbe.classifyEquiv J x.val y.val a = u :=
    (Gerbe.classifyEquiv J x.val y.val).apply_symm_apply u
  have t : Gerbe.normalizedArrow J x.val y.val (Gerbe.lineArrow J a) = u :=
    Subtype.ext ((Gerbe.normalizedArrow_apply J a).trans (congrArg Subtype.val p))
  exact (congrArg (normalization J Fact.out Fact.out r).base.map t.symm).trans
    (Gerbe.normalization_square J a)

end Join

namespace Charts
variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance bigMember : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallMember : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "D" => Moduli.Partitions.cut e d

abbrev Domain (r : ℕ) [NeZero r] := Orbifold.Action.Chart (normalized J (big_two e d) (small_two e d) r)

def topological (r : ℕ) [NeZero r] : Domain e d r ⥤ RootCurve m r :=
  (normalization J (big_two e d) (small_two e d) r).base ⋙
    (reindexMap e d r).base ⋙ (Moduli.Cut.ambient D r).base ⋙ RootCurve.toRoots m r

def algebraic (r : ℕ) [NeZero r] : Domain e d r ⥤ RootCurve m r :=
  source J r ⋙ (relabel (permutation e d) r).lift O ⋙ evaluateCurve m r

def comparison (x : Domain e d r) :
    (topological e d r).obj x ≅ (algebraic e d r).obj x := reindexIso e d x.val

end Charts

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

