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
public import LeanK6.Moduli.RootStacks.Metrics.Room
public import LeanK6.Moduli.Stacks.Uniformization.Inside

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

theorem base_place : (place x 0).base = baseCurve m r x :=
  (near_place x).self_of_nhds.2.trans (congrArg (baseCurve m r) ((D).normal.centre x))

def towards : (toSphere m r).obj ((U).vertex x) ⟶ spherePoint (place x 0).label :=
  ontoSphere (place x 0) (base_place x)

def arcTo (z : (M).V) : Path x ((D).normal.c x z) :=
  ((Path.segment 0 z).map ((D).normal.c x).continuous).cast ((D).normal.centre x).symm rfl

theorem on_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {ε : ℝ}
    (pos : 0 < ε) (e : z ∈ ball 0 ε) (i : I) : Path.segment 0 z i ∈ ball 0 ε := by
  apply (convex_ball (0:E) _).segment_subset (mem_ball_self pos) e
  rw [← Path.range_segment]
  exact Set.mem_range_self i

theorem arcTo_eq {z : (M).V} (hz : z ∈ ball 0 ((D).normal.r x)) :
    (U).segment ⟦arcTo x z⟧ = (D).normal.leg ((U).vertex x) z := by
  apply (D).normal.local_segment hz
  exact fun i => ⟨(Path.segment 0 z) i,on_segment ((D).normal.pos x) hz i,rfl⟩

theorem path_near : ∀ᶠ z in 𝓝 (0:(M).V), ∃ p : Path (place x 0) (place x z),
    ∀ t, (p t).base = baseCurve m r (arcTo x z t) := by
  obtain ⟨ε,pos,h⟩ := Metric.mem_nhds_iff.mp (near_place x)
  filter_upwards [Metric.ball_mem_nhds (0:(M).V) pos] with z hz
  let p : Path (place x 0) (place x z) := {
    toFun := place x ∘ (Path.segment 0 z)
    source' := by simp
    target' := by simp
    continuous_toFun := continuous_iff_continuousAt.mpr
      fun i => (h (on_segment pos hz i)).1.comp (Path.segment 0 z).continuous.continuousAt }
  exact ⟨p,fun i => (h (on_segment pos hz i)).2⟩

end LeanK6.Divisibility.RootMetric
end
