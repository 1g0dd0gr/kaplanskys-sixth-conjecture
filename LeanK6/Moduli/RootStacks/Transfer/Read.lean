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
public import LeanK6.Moduli.RootStacks.Transfer.Root
public import LeanK6.Moduli.RootStacks.Atlases.ChartPullback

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

variable {m n r : ℕ} [NeZero r] [Fact (2 ≤ m)] [Fact (2 ≤ n)]

local notation "hm" => (Fact.out : 2 ≤ m)
local notation "hn" => (Fact.out : 2 ≤ n)
local notation "M" => Bundled.presentation m r
local notation "N" => Fibered.PositiveFormStack.metric (RootMetric.metricStack m r) ()
local notation "φ₀" => RootMetric.curves m r
local notation "κ" => RootSpace.fromCurves (m:=m) (r:=r)

open Presentations

variable {f : Twisted m r →* Twisted n r} (P Q : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)
    (E : LocalSystem (RootSpace.atlas n r).Orb) (s : E.Semisimple) (a : E.H)

theorem chart_source (p : Labelled m r) (v : Directions m r) :
    ((chartSlice P).pull E s a ()).val (spherePoint p) v =
      E.T (toCurves.map (P.base.map (atRoot p.proj)))
        (atLift hm ((E.pull toCurves).pull P.base)
          ((E.pull toCurves).pullH P.base (E.pullH toCurves a)) p v) := by
  have t := to_admissible.semisimple E s
  refine (Uniformization.Model.Slice.evaluate_change (RootSpace.equivalence (m:=m) (r:=r))
    P.geometric (RootSpace.equivalence (m:=n) (r:=r)) (chartComparison P) E s t a ()
    (spherePoint p) v).trans ?_
  change E.parallel ((chartComparison P).app (rootPoint p.proj))
    ((P.geometric.pull (E.pull toCurves) t (E.pullH toCurves a) ()).val (spherePoint p) v) = _
  rw [chartComparison_app,P.pull_source]
  change E.T (Groupoid.inv (toCurves.map (P.base.map (inv (atRoot p.proj))))) _ = _
  simp only [Groupoid.inv_eq_inv,Functor.map_inv,IsIso.inv_inv]

theorem chart_equation (e : P.base ⟶ Q.base)
    (u : Corresponds hm e (E.pull toCurves) (E.pullH toCurves a))
    (p : Labelled m r) (v : Directions m r) :
    ((chartSlice Q).pull E s a ()).val (spherePoint p) v =
      E.parallel (toCurves.map (e.app (fromCurves.obj (point (fromStable p.proj)))))
        (((chartSlice P).pull E s a ()).val (spherePoint p) v) := by
  rw [chart_source,chart_source,u]
  refine ((E.pull toCurves).forward e).natural (atRoot p.proj) _ |>.symm.trans ?_
  exact along_pull E toCurves _ _

end LeanK6.Divisibility.RootTransfer
end
