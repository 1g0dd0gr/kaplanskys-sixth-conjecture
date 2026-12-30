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
public import LeanK6.Moduli.RootStacks.Metrics.Compare
public import LeanK6.Moduli.RootStacks.Atlases.Bridge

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
local notation "c" => coordinatesAt m r

variable (p : (Bundle.objects m r).C) {x : CoordSpace (m-2)}

open RootComparison

def arrow (v : (Bundle.arrows m r).C) : Arrows m r :=
  (Reindex.coords (RootSpace.atlas m r) (realization m r) ((arrows m r).symm v)).2.2

theorem arrow_cont : Continuous (arrow (m:=m) (r:=r)) :=
  (Reindex.coords_cont (RootSpace.atlas m r) (realization m r)).snd.snd.comp
    (arrows m r).symm.continuous

theorem arrow_src (v : (Bundle.arrows m r).C) :
    (arrow v).src = chartBase m r ((M).s.map v) := by
  obtain ⟨u,rfl⟩ := (arrows m r).surjective v
  rw [arrow,Homeomorph.symm_apply_apply]
  exact congrArg (chartBase m r) (code_src u).symm

theorem arrow_tgt (v : (Bundle.arrows m r).C) :
    (arrow v).tgt = chartBase m r ((M).t.map v) := by
  obtain ⟨u,rfl⟩ := (arrows m r).surjective v
  rw [arrow,Homeomorph.symm_apply_apply]
  exact congrArg (chartBase m r) (code_tgt u).symm

theorem near (h : x ∈ (c p).e.source) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (c p).e.source,
      ∃ t : Twisted m r, ∀ᶠ z in 𝓝 y,
        (localLift p hy).label z = t • (localLift p h).label z := by
  filter_upwards [eventually_eventually_nhds.mpr (on_branch p h),
    eventually_eventually_nhds.mpr (agrees p h)] with y ha hd
  intro hy
  let v : CoordSpace (m-2) → Arrows m r :=
    fun z => ⟨underlying p z,underlying p z,𝟙 _⟩
  obtain ⟨t,ht⟩ := branches (x:=y) (v:=v) (a:=branch p x) (b:=branch p y) (by
    filter_upwards [ha,on_branch p hy,(c p).e.open_source.mem_nhds hy] with z hz hu hv
    exact ⟨hz.1,hu.1,(RootSpace.atlas m r).unit.continuousAt.comp
      (underlying_continuous p hv),hz.2.symm,hu.2.symm⟩)
  refine ⟨t,?_⟩
  filter_upwards [ht,hd,agrees p hy] with z h₁ h₂ h₃
  rw [h₂,h₃,h₁]

end LeanK6.Divisibility.RootMetric
end
