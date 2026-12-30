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
public import LeanK6.Moduli.RootStacks.Transfer.Diagram
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchProjection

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

theorem semisimple_of_equivalence {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y]
    (c : X ≌ Y) (E : LocalSystem Y) (s : (E.pull c.functor).Semisimple) : E.Semisimple := by
  have w : ((E.pull c.functor).pull c.inverse).Semisimple := fun x =>
    (s _).onto (f:=c.inverse.mapVertexGroup x) (fun g => c.inverse.map_surjective g)
  exact fun x => (w x).transport (E.parallel (c.counitIso.hom.app x))
    (fun p v => (E.forward c.counitIso.hom).natural p v)

theorem chart_projection (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    (Clutching.curves m r).dm.includePart () ⋙ (Clutching.toRoots m r).functor =
      rootAxis m r := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y p
  apply heq_of_eq
  exact congrArg (fun q => (RootSpace.fromCurves (m:=m) (r:=r)).map ((RootMetric.curves m r).map q)) (Clutching.project_part p)

variable {D : PositiveFormStack.{1,1}} {T : Type} [Groupoid.{0} T]
    (f : (RootMetric.metricStack m r).Map D (RootMetric.metricStack n r))
    (j : D.Orb ≌ T) (G : (rootAtlas m r).Orb × T ⥤ (rootAtlas n r).Orb)
    (α : family f ⋙ (Clutching.toRoots n r).functor ⟶
      ((Clutching.toRoots m r).functor.prod j.functor) ⋙ G)
    {d e : T} (γ : d ⟶ e) (E : LocalSystem (rootAtlas n r).Orb) (s : E.Semisimple) (a : E.H)

include α s

theorem parameter :
    Corresponds hm (alongPath G γ) E a := by
  have h := axis f () (Clutching.toRoots m r).functor (Clutching.toRoots n r) j G α γ E s a
  erw [chart_projection m r] at h
  let c := (algebraicComparison m r).trans RootSpace.result
  exact corresponds _ E a
    (semisimple_of_equivalence c (E.pull (atPoint G d)) h.first)
    (semisimple_of_equivalence c (E.pull (atPoint G e)) h.last) h

end LeanK6.Divisibility.RootTransfer
end
