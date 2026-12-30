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
public import LeanK6.Moduli.RootStacks.Metrics.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open Algebraic RootAlgebra Moduli Moduli.RootCurve RootSpace
open CategoryTheory LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out
open Presentations NormalAction Orbifold RootComparison
open scoped unitInterval

local notation "U" => Algebraic.Presentation.atlas (presentation m r)
local notation "C₀" => RootSpace.atlas m r
local notation "S" => sphereAtlas m r
local notation "R" => refinement m r
local notation "D" => Fibered.PositiveFormStack.metric (metricStack m r) ()
local notation "N" => sphereNormal r (Fact.out : 2 ≤ m)

local notation "L" => labelledSpace r (Fact.out : 2 ≤ m)
local notation "W" => display m r

variable (x : (presentation m r).Obj)

local notation "π₀" => Presentation.point (presentation m r) x

def forgetUnit : (W).toAction ⋙ labels m r ⟶ 𝟭 (C₀).Orb where
  app y := (W).presents.compare y
  naturality {y z} a := by
    change (realize m r).map ((Orbifold.Action.labels (L).M).map
      ((L).test.map.map ((W).presents.sectionMap.map a))) ≫ _ = _
    rw [(L).read]
    exact (W).presents.counit.naturality a

theorem unit_eq (a : Labelled m r) :
    (labels m r).map ((W).unit.arrows.app (modelPoint a)) =
      forgetUnit.app ((realize m r).obj (modelPoint a)) := by
  change (realize m r).map ((Orbifold.Action.labels (L).M).map
    ((L).test.map.map ((W).presents.undo (modelPoint a)))) = _
  rw [(L).read]
  exact (W).presents.map_undo _

def traceLabels : toSphere m r ⋙ labels m r ⟶ (𝟭 (U).Orb) ⋙ curves m r :=
  Functor.whiskerLeft (curves m r) forgetUnit

def traceAt := link (place x 0) (base_place x)

theorem triangle :
    (labels m r).map (towards x) ≫ traceAt x = traceLabels.app ((U).vertex x) := by
  unfold towards ontoSphere
  rw [Functor.map_comp,Category.assoc,unit_eq]
  change ((W).toAction ⋙ labels m r).map (inv (traceAt x)) ≫
      forgetUnit.app _ ≫ traceAt x = forgetUnit.app _
  rw [← Category.assoc,forgetUnit.naturality]
  simp only [Functor.id_map,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end LeanK6.Divisibility.RootMetric
end
