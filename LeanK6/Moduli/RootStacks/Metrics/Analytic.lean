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
public import LeanK6.Moduli.RootStacks.Metrics.Along
public import LeanK6.Moduli.Stacks.Uniformization.Branch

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

theorem label_end {z : (M).V} {b : (L).Obj}
    (e : b = (⟨(place x z).label⟩ : (L).Obj))
    (h : (place x z).base = baseCurve m r ((D).normal.c x z))
    (p : Path (place x 0) (place x z))
    (hp : ∀ t, (p t).base = baseCurve m r (arcTo x z t)) :
    ∃ a : (S).point ((toSphere m r).obj ((U).vertex ((D).normal.c x z))) ⟶ b,
      (toSphere m r).map ((U).segment ⟦arcTo x z⟧) ≫ (S).jump a =
        towards x ≫ (L).test.map.map (modelEdge (place x 0).label b.val 1) := by
  subst b
  obtain ⟨a,ha⟩ := sphere_vertical h
  refine ⟨a,?_⟩
  exact (congrArg ((toSphere m r).map ((U).segment ⟦arcTo x z⟧) ≫ ·) ha.symm).trans
    (along_label (arcTo x z) p (base_place x) h hp)

def analyticBranch : Uniformization.Normal.Branch (D).normal (N) (toSphere m r) ((U).vertex x) where
  point := spherePoint (place x 0).label
  arrow := towards x
  φ := normalMap x
  centre := normal_zero x
  hol := normal_hol x
  nearby := by
    filter_upwards [path_near x,near_place x,label_place x,ball_mem_nhds _ ((D).normal.pos x)]
      with z hz h e w
    obtain ⟨p,hp⟩ := hz
    rw [← arcTo_eq x w]
    obtain ⟨a,ha⟩ := label_end x e h.2 p hp
    exact ⟨a,ha.trans (congrArg (towards x ≫ ·)
      ((L).leg_eq (spherePoint (place x 0).label) (normalMap x z)).symm)⟩

theorem analytic : (D).normal.Analytic (N) (toSphere m r) :=
  Uniformization.Normal.analytic_iff.mpr ⟨toSphere_charted,fun a => ⟨analyticBranch ((U).point a)⟩⟩

theorem tangent_onto : Function.Surjective (analyticBranch x).tangent :=
  normal_surj x

end LeanK6.Divisibility.RootMetric
end
