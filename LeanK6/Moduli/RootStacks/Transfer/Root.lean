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
public import LeanK6.Moduli.RootStacks.Transfer.Equation
public import LeanK6.Moduli.RootStacks.Metrics.Detect
public import LeanK6.Moduli.RootStacks.Atlases.Realization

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

variable {Y : Type} [Groupoid.{0} Y]
    {f g : (rootAtlas m r).Orb ⥤ Y} (e : f ⟶ g) (E : LocalSystem Y) (a : E.H)

def rootAxis (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :=
  RootMetric.curves m r ⋙ RootSpace.fromCurves

def Corresponds {m r : ℕ} [NeZero r] (h : 2 ≤ m)
    {f g : (rootAtlas m r).Orb ⥤ Y} (e : f ⟶ g) (E : LocalSystem Y) (a : E.H) :=
  ∀ (p : Labelled m r) (v : (stack r h).K.E),
    atLift h (E.pull g) (E.pullH g a) p v =
      E.parallel (e.app (rootPoint p.proj)) (atLift h (E.pull f) (E.pullH f a) p v)

theorem coordinate (s : (E.pull f).Semisimple) (t : (E.pull g).Semisimple)
    (u : Equation (N).normal E a (Functor.whiskerLeft (rootAxis m r) e)) :
    ∀ b v, intrinsic ((E.pull g).pull (κ)) ((E.pull g).pullH (κ) (E.pullH g a)) b v =
      E.parallel (e.app ((κ).obj (point b)))
        (intrinsic ((E.pull f).pull (κ)) ((E.pull f).pullH (κ) (E.pullH f a)) b v) := by
  let P := (E.forward e).restrict (κ)
  refine (RootMetric.detect P (from_admissible.semisimple _ s)
    (from_admissible.semisimple _ t) _ _).mp ?_
  obtain ⟨w,rfl⟩ := E.class_surjective a
  exact fun x v => u.value _ v

theorem corresponds (s : (E.pull f).Semisimple) (t : (E.pull g).Semisimple)
    (u : Equation (N).normal E a (Functor.whiskerLeft (rootAxis m r) e)) :
    Corresponds hm e E a := by
  intro p v
  let x := Room.home p
  have h := coordinate e E a s t u x.base (identify x v)
  rw [at_label _ t,at_label _ s] at h
  let q := atLabel x
  let b := atLift hm (E.pull f) (E.pullH f a) p v
  apply (E.parallel (g.map q)).symm.injective
  refine h.trans ?_
  change E.parallel (e.app _) (E.T (f.map q) b) =
    E.T (g.map q) (E.parallel (e.app _) b)
  apply (E.parallel (g.map q)).injective
  rw [← E.parallel_comp,← e.naturality q,E.parallel_comp,E.parallel_T,E.parallel_T]

end LeanK6.Divisibility.RootTransfer
end
