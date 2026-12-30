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
public import LeanK6.Moduli.RootStacks.Metrics.Tangent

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

def place : (M).V → Room m r := branch (π₀) 0 ∘ parameter (D) x

theorem parameter_tendsto : Tendsto (parameter (D) x) (𝓝 0) (𝓝 0) := by
  simpa only [parameter_zero] using (parameter_hol (D) x).continuousAt.tendsto

theorem normal_tendsto : Tendsto (normalMap x) (𝓝 0) (𝓝 0) := by
  simpa only [normal_zero] using (normal_hol x).continuousAt.tendsto

theorem near_place : ∀ᶠ z in 𝓝 (0:(M).V), ContinuousAt (place x) z ∧
    (place x z).base = baseCurve m r ((D).normal.c x z) := by
  have v := (coordinatesAt m r (π₀)).source
  filter_upwards [(parameter_tendsto x).eventually (on_branch (π₀) v),
    ((parameter_hol (D) x).of_le (m:=0) bot_le).eventually (by simp),
    parameter_near (D) x] with z hz ha hp
  change ContDiffAt ℂ 0 (parameter (D) x) z at ha
  exact ⟨hz.1.comp ha.continuousAt,hz.2.trans (congrArg (chartBase m r) hp.2)⟩

theorem label_place : ∀ᶠ z in 𝓝 (0:(M).V),
    (N).c (⟨(place x 0).label⟩ : (L).Obj) (normalMap x z) =
      (⟨(place x z).label⟩ : (L).Obj) := by
  have v := (coordinatesAt m r (π₀)).source
  have e : (place x 0).label = (patchLift x).center := by
    rw [place,Function.comp_apply,parameter_zero]
    rfl
  rw [e]
  filter_upwards [(normal_tendsto x).eventually ((L).agrees ⟨(patchLift x).center⟩),
    (parameter_tendsto x).eventually (agrees (π₀) v)] with z h k
  exact h.trans (congrArg Orbifold.Action.Chart.mk k)

end LeanK6.Divisibility.RootMetric
end
