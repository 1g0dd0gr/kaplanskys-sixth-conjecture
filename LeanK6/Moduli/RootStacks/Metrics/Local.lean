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
public import LeanK6.Moduli.RootStacks.Metrics.Directions
public import LeanK6.Moduli.RootStacks.Metrics.Atlas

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
open CategoryTheory

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out

def coordinatesAt (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : (presentation m r).Charts :=
  (Bundle.smooth m r Fact.out).chart

local notation "c" => coordinatesAt m r

theorem component_base (i : TreeIndex m) (u : (Bundle.Object r i).C) :
    chartBase m r ((Bundle.objIn r i).app u) =
      (chartPoints (tree i) r ℂ u).frame.curve := by
  change realization m r (objectHomeo m r ⟨i,u⟩) = _
  rw [realization_eq,RootComparison.Etale.analytic_eq,ContinuousMap.comp_apply]
  exact congrArg (finiteBase m r) ((objectHomeo m r).symm_apply_apply ⟨i,u⟩)

variable (p : (Bundle.objects m r).C) {x : CoordSpace (m-2)}

def underlying (z : (M).V) := chartBase m r ((c p).e z)

theorem underlying_continuous (h : x ∈ (c p).e.source) : ContinuousAt (underlying p) x :=
  (chartBase m r).continuous.continuousAt.comp ((c p).e.continuousAt h)

theorem lifted_derivative (h : x ∈ (c p).e.source) {P : (M).V → Room m r}
    (d : ContinuousAt P x) (e : ∀ᶠ z in 𝓝 x, (P z).base = underlying p z) :
    Immerses (((immersed Fact.out).normal (P x).label).ε ∘ fun z => (P z).label) x := by
  obtain ⟨i,g,eg,hg⟩ := component (Bundle.Object (m:=m) r) (c p).e
    (start ((Bundle.smooth m r Fact.out).frame p) h)
  let q := fun z => chartPoints (tree i) r ℂ (g z)
  have e' : ∀ᶠ z in 𝓝 x, (P z).base = (q z).frame.curve := by
    filter_upwards [eg,e] with z ez hz
    exact hz.trans ((congrArg (chartBase m r) ez.symm).trans (component_base i (g z)))
  apply normalize (C:=tree i) (Room.cont_label.continuousAt.comp d) (phase_zone _ e'.self_of_nhds)
  apply coordinates d e'
  have eq : (fun z => (q z).encode) = fun z => Principal.read (sliceDenom (tree i) r) (g z) :=
    funext fun z => read_chart _
  rw [eq]
  exact principal _ hg

end LeanK6.Divisibility.RootMetric
end
