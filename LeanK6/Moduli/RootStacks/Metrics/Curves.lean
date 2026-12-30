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
public import LeanK6.Moduli.RootStacks.Metrics.ClosedHermitianForm
public import LeanK6.Moduli.RootStacks.Atlases.Uniform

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

abbrev curves (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :=
  (algebraicComparison m r).functor

def baseCurve (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    C((presentation m r).Obj,RootCurve m r) :=
  (chartBase m r).comp (presentation m r).point.toContinuousMap

theorem map_charted {A B : Orbifold.Atlas} (f : A.Map B) :
    Charted f.induced := by
  rintro x y p ⟨g,rfl⟩
  exact ⟨f.base.map g,f.map_jump g⟩

theorem refinement_charted {A B : Orbifold.Atlas} (f : A.Refinement B) :
    Charted f.inverse := by
  rintro x y p ⟨g,rfl⟩
  rw [f.inverse_jump]
  exact ⟨_,rfl⟩

theorem comparison_charted : Charted (curves m r) :=
  (refinement_charted (R)).comp
    (map_charted (Reindex.chart (C₀) (realization m r)))

def overChart (x : (M).Obj) :
    point (baseCurve m r x) ⟶ (curves m r).obj ((U).vertex x) :=
  (Etale.Bundled.rootEquivalence m r).functor.map
    ((R).up ((Realization m r).vertex ((objectMap m r).symm x)))

theorem up_vertical {A B : Orbifold.Atlas} (f : A.Refinement B) (x : A.Orb) :
    Vertical (f.up x) := ⟨_,rfl⟩

theorem over_vertical (x : (M).Obj) : Vertical (overChart x) :=
  map_charted (Reindex.chart (C₀) (realization m r))
    (up_vertical (R) ((Realization m r).vertex ((objectMap m r).symm x)))

theorem over_segment {x y : (M).Obj} (p : Path x y) :
    (C₀).segment ⟦p.map (baseCurve m r).continuous⟧ ≫ overChart y =
      overChart x ≫ (curves m r).map ((U).segment ⟦p⟧) := by
  let q := p.map (objectMap m r).symm.continuous
  let f := Reindex.chart (C₀) (realization m r)
  have h := congrArg (fun w => f.induced.map w) ((R).up_segment ⟦q⟧)
  rw [Functor.map_comp,Functor.map_comp,f.map_segment,(R).proj.map_segment] at h
  exact h

end LeanK6.Divisibility.RootMetric
end
